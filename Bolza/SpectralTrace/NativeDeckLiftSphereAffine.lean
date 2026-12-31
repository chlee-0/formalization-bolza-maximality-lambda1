/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.SpectralTrace.NativeDeckLiftAffineGrowth
public import Bolza.R2EOctagonBelyiSide.NormalizedChart
public import Bolza.R2EOctagonBelyiSide.RemovableComparison
import Mathlib.Analysis.Normed.Field.Lemmas

/-! In the actual Riemann-sphere atlas, a biholomorphism fixing infinity is affine. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Bolza.SpectralTrace.NativeDeckLiftSphereAffine

open Set Topology Filter Bornology
open scoped ContDiff Manifold
open R2EOctagonBelyiSide.SphereComplex
open R2EOctagonBelyiSide.SphereReciprocal (reciprocal_coe)
open R2EOctagonBelyiSide.NormalizedChart (finiteChart_atlas finiteChart_mem)
open R2EOctagonBelyiSide.RemovableComparison (chart_germ_iff)
open NativeDeckLiftAffineGrowth (affine_of_reciprocal_germ)

local notation "IC" => 𝓘(ℂ)

def finiteExpr (e : OnePoint ℂ ≃ₜ OnePoint ℂ) (z : ℂ) : ℂ :=
  finiteChart (e (z : OnePoint ℂ))

def infinityExpr (e : OnePoint ℂ ≃ₜ OnePoint ℂ) (w : ℂ) : ℂ :=
  infinityChart (e (infinityChart.symm w))

theorem infinityChart_atlas : infinityChart ∈ atlas ℂ (OnePoint ℂ) := by
  change infinityChart ∈ ({finiteChart, infinityChart} : Set _)
  simp

theorem infinityChart_mem : (OnePoint.infty : OnePoint ℂ) ∈ infinityChart.source := by
  rw [infinityChart_source]
  exact OnePoint.infty_ne_coe _

theorem infinityChart_zero : infinityChart.symm 0 = (OnePoint.infty : OnePoint ℂ) := by
  rw [← infinityChart_infty]
  exact infinityChart.left_inv infinityChart_mem

theorem finiteExpr_coe (e : OnePoint ℂ ≃ₜ OnePoint ℂ) (he : e OnePoint.infty = OnePoint.infty)
    (z : ℂ) : (finiteExpr e z : OnePoint ℂ) = e (z : OnePoint ℂ) := by
  have hm : e (z : OnePoint ℂ) ∈ finiteChart.source := by
    rw [finiteChart_source]
    exact fun h => OnePoint.coe_ne_infty z (e.injective (h.trans he.symm))
  rw [← finiteChart_symm_apply]
  exact finiteChart.left_inv hm

theorem finiteExpr_differentiable (e : OnePoint ℂ ≃ₜ OnePoint ℂ) (he : e OnePoint.infty = OnePoint.infty)
    (ha : ContMDiff IC IC ω e) : Differentiable ℂ (finiteExpr e) := by
  intro z
  have hm : e (z : OnePoint ℂ) ∈ finiteChart.source := by
    rw [← finiteExpr_coe e he]
    exact finiteChart_mem _
  have hz := ((chart_germ_iff finiteChart_atlas finiteChart_atlas (finiteChart_mem z) hm).mp
    (ha (z : OnePoint ℂ))).2
  simp only [finiteChart_coe, finiteChart_symm_apply] at hz
  exact hz.differentiableAt

theorem infinityExpr_analyticAt (e : OnePoint ℂ ≃ₜ OnePoint ℂ) (he : e OnePoint.infty = OnePoint.infty)
    (ha : ContMDiff IC IC ω e) : AnalyticAt ℂ (infinityExpr e) 0 := by
  have hm : e OnePoint.infty ∈ infinityChart.source := by rw [he]; exact infinityChart_mem
  have h := ((chart_germ_iff infinityChart_atlas infinityChart_atlas infinityChart_mem hm).mp
    (ha OnePoint.infty)).2
  rw [infinityChart_infty] at h
  exact h

theorem infinityExpr_zero (e : OnePoint ℂ ≃ₜ OnePoint ℂ) (he : e OnePoint.infty = OnePoint.infty) :
    infinityExpr e 0 = 0 := by
  rw [infinityExpr, infinityChart_zero, he, infinityChart_infty]

theorem infinityExpr_deriv_ne_zero (e : OnePoint ℂ ≃ₜ OnePoint ℂ)
    (he : e OnePoint.infty = OnePoint.infty) (ha : ContMDiff IC IC ω e)
    (hai : ContMDiff IC IC ω e.symm) : deriv (infinityExpr e) 0 ≠ 0 := by
  have hei : e.symm OnePoint.infty = OnePoint.infty := by
    exact (congrArg e.symm he).symm.trans (e.symm_apply_apply _)
  have h : infinityExpr e.symm ∘ infinityExpr e =ᶠ[𝓝 (0 : ℂ)] id := by
    have hz : (0 : ℂ) ∈ infinityChart.target := infinityChart_infty ▸ infinityChart.map_source infinityChart_mem
    have hs := infinityChart.open_target.mem_nhds hz
    have hc : ContinuousAt (e ∘ infinityChart.symm) (0 : ℂ) :=
      e.continuous.continuousAt.comp (infinityChart.continuousOn_symm.continuousAt hs)
    have hm : ∀ᶠ w in 𝓝 (0 : ℂ), e (infinityChart.symm w) ∈ infinityChart.source :=
      hc.preimage_mem_nhds (by
        change infinityChart.source ∈ 𝓝 (e (infinityChart.symm 0))
        rw [infinityChart_zero, he]
        exact infinityChart.open_source.mem_nhds infinityChart_mem)
    filter_upwards [hm, hs] with w hw hw'
    change infinityChart (e.symm (infinityChart.symm (infinityChart (e (infinityChart.symm w))))) = w
    rw [infinityChart.left_inv hw, e.symm_apply_apply, infinityChart.right_inv hw']
  have hd := (infinityExpr_analyticAt e he ha).differentiableAt.hasDerivAt
  have hd' : HasDerivAt (infinityExpr e.symm) (deriv (infinityExpr e.symm) 0) (infinityExpr e 0) := by
    rw [infinityExpr_zero e he]
    exact (infinityExpr_analyticAt e.symm hei hai).differentiableAt.hasDerivAt
  have hu := (hd'.comp (0 : ℂ) hd).unique ((hasDerivAt_id (0 : ℂ)).congr_of_eventuallyEq h)
  intro hzero
  rw [hzero, mul_zero] at hu
  exact zero_ne_one hu

theorem infinityExpr_reciprocal (e : OnePoint ℂ ≃ₜ OnePoint ℂ)
    (he : e OnePoint.infty = OnePoint.infty) :
    (fun z : ℂ => infinityExpr e z⁻¹) =ᶠ[cobounded ℂ] fun z => (finiteExpr e z)⁻¹ := by
  have ht : Tendsto (fun z : ℂ => e (z : OnePoint ℂ)) (cobounded ℂ) (𝓝 OnePoint.infty) := by
    rw [← he, Metric.cobounded_eq_cocompact, ← coclosedCompact_eq_cocompact]
    exact e.continuous.continuousAt.tendsto.comp OnePoint.tendsto_coe_infty
  have hn := ht.eventually_ne (OnePoint.infty_ne_coe (0 : ℂ))
  filter_upwards [eventually_ne_cobounded (0 : ℂ), hn] with z hz hez
  have hf : finiteExpr e z ≠ 0 := fun h => hez (by rw [← finiteExpr_coe e he z, h])
  change infinityChart (e (infinityChart.symm z⁻¹)) = (finiteExpr e z)⁻¹
  rw [infinityChart_symm_apply, reciprocal_coe (inv_ne_zero hz), one_div, inv_inv,
    ← finiteExpr_coe e he z, infinityChart_coe hf, one_div]

theorem exists_affine_of_fixes_infty (e : OnePoint ℂ ≃ₜ OnePoint ℂ)
    (he : e OnePoint.infty = OnePoint.infty) (ha : ContMDiff IC IC ω e)
    (hai : ContMDiff IC IC ω e.symm) :
    ∃ a b : ℂ, a ≠ 0 ∧ ∀ z : ℂ, e (z : OnePoint ℂ) = ((a * z + b : ℂ) : OnePoint ℂ) := by
  have hn := infinityExpr_deriv_ne_zero e he ha hai
  have h := affine_of_reciprocal_germ (finiteExpr_differentiable e he ha)
    (infinityExpr_analyticAt e he ha).differentiableAt (infinityExpr_zero e he) hn
    (infinityExpr_reciprocal e he)
  exact ⟨(deriv (infinityExpr e) 0)⁻¹, finiteExpr e 0, inv_ne_zero hn,
    fun z => (finiteExpr_coe e he z).symm.trans (congrArg ((↑) : ℂ → OnePoint ℂ) (h z))⟩

end Bolza.SpectralTrace.NativeDeckLiftSphereAffine
