/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.R2EOctagonBelyiSide.SphereComplex
public import Bolza.WPNativeComplexCover
public import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Holomorphic affine and reciprocal automorphisms of the literal complex sphere. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.R2EOctagonBelyiSide.SphereAffine

open Filter Set Topology
open scoped ContDiff Manifold
open Bolza.R2EOctagonBelyiSide.SphereComplex
open Bolza.R2EOctagonBelyiSide.SphereReciprocal

local notation "IC" => 𝓘(ℂ)

private theorem finite_mem_atlas : finiteChart ∈ atlas ℂ (OnePoint ℂ) := by
  change finiteChart ∈ ({finiteChart, infinityChart} : Set _)
  simp

private theorem infinity_mem_atlas : infinityChart ∈ atlas ℂ (OnePoint ℂ) := by
  change infinityChart ∈ ({finiteChart, infinityChart} : Set _)
  simp

private theorem finite_coe_source (z : ℂ) : (z : OnePoint ℂ) ∈ finiteChart.source := by
  rw [finiteChart_source]
  exact OnePoint.coe_ne_infty z

private theorem infinity_infty_source : (OnePoint.infty : OnePoint ℂ) ∈ infinityChart.source := by
  rw [infinityChart_source]
  exact OnePoint.infty_ne_coe _

private theorem reciprocal_coe_source (z : ℂ) : reciprocal (z : OnePoint ℂ) ∈ infinityChart.source := by
  rw [infinityChart_source]
  intro h
  have h' : reciprocal (z : OnePoint ℂ) = ((0 : ℂ) : OnePoint ℂ) := h
  exact OnePoint.coe_ne_infty z (reciprocal.injective (h'.trans reciprocal_infty.symm))

theorem reciprocal_analytic : ContMDiff IC IC ω reciprocal := by
  intro q
  induction q using OnePoint.rec with
  | infty =>
    have hy : reciprocal (OnePoint.infty : OnePoint ℂ) ∈ finiteChart.source := by
      rw [reciprocal_infty]
      exact finite_coe_source 0
    apply WPNativeComplexCover.manifold_of_expression reciprocal infinityChart infinity_mem_atlas
      finiteChart finite_mem_atlas OnePoint.infty infinity_infty_source hy
      reciprocal.continuous.continuousAt
    have he : (fun w : ℂ => finiteChart (reciprocal (infinityChart.symm w))) = id := by
      funext w
      rw [infinityChart_symm_apply, reciprocal_involutive, finiteChart_coe] <;> rfl
    rw [he]
    exact contDiffAt_id
  | coe z =>
    apply WPNativeComplexCover.manifold_of_expression reciprocal finiteChart finite_mem_atlas
      infinityChart infinity_mem_atlas (z : OnePoint ℂ) (finite_coe_source z) (reciprocal_coe_source z)
      reciprocal.continuous.continuousAt
    have he : (fun w : ℂ => infinityChart (reciprocal (finiteChart.symm w))) = id := by
      funext w
      rw [infinityChart_apply, finiteChart_symm_apply, reciprocal_involutive, finiteChart_coe] <;> rfl
    rw [he]
    exact contDiffAt_id

def affinePlane (a b : ℂ) (ha : a ≠ 0) : ℂ ≃ₜ ℂ where
  toFun z := a * z + b
  invFun z := (z - b) / a
  left_inv z := by
    change (a * z + b - b) / a = z
    field_simp [ha] <;> ring
  right_inv z := by
    change a * ((z - b) / a) + b = z
    field_simp [ha] <;> ring
  continuous_toFun := (continuous_const.mul continuous_id).add continuous_const
  continuous_invFun := (continuous_id.sub continuous_const).div_const a

def affine (a b : ℂ) (ha : a ≠ 0) : OnePoint ℂ ≃ₜ OnePoint ℂ :=
  (affinePlane a b ha).onePointCongr

@[simp] theorem affine_coe (a b : ℂ) (ha : a ≠ 0) (z : ℂ) :
    affine a b ha (z : OnePoint ℂ) = ((a * z + b : ℂ) : OnePoint ℂ) := rfl

@[simp] theorem affine_infty (a b : ℂ) (ha : a ≠ 0) :
    affine a b ha OnePoint.infty = OnePoint.infty := rfl

private theorem affine_reciprocal_expression {a b w : ℂ} (ha : a ≠ 0) (hw : a + b * w ≠ 0) :
    infinityChart (affine a b ha (infinityChart.symm w)) = w / (a + b * w) := by
  by_cases h : w = 0
  · subst w
    rw [infinityChart_symm_apply, reciprocal_zero, affine_infty, infinityChart_infty, zero_div]
  · have he : (a * (1 / w) + b) * w = a + b * w := by field_simp [h] <;> ring
    have hne : a * (1 / w) + b ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at he
      exact hw he.symm
    rw [infinityChart_symm_apply, reciprocal_coe h, affine_coe, infinityChart_coe hne]
    apply (div_eq_div_iff hne hw).mpr
    simpa only [one_mul, mul_comm w (a * (1 / w) + b)] using he.symm

private theorem affine_analytic_infty (a b : ℂ) (ha : a ≠ 0) :
    ContMDiffAt IC IC ω (affine a b ha) OnePoint.infty := by
  have hy : affine a b ha OnePoint.infty ∈ infinityChart.source := by
    rw [affine_infty]
    exact infinity_infty_source
  apply WPNativeComplexCover.manifold_of_expression (affine a b ha)
    infinityChart infinity_mem_atlas infinityChart infinity_mem_atlas OnePoint.infty
    infinity_infty_source hy (affine a b ha).continuous.continuousAt
  rw [infinityChart_infty]
  have h0 : a + b * (0 : ℂ) ≠ 0 := by simpa using ha
  have hD : ContDiffAt ℂ ω (fun w : ℂ => a + b * w) (0 : ℂ) :=
    contDiffAt_const.add (contDiffAt_const.mul contDiffAt_id)
  apply (contDiffAt_id.div hD h0).congr_of_eventuallyEq
  filter_upwards [hD.continuousAt.eventually_ne h0] with w hw
  exact affine_reciprocal_expression ha hw

theorem affine_analytic (a b : ℂ) (ha : a ≠ 0) : ContMDiff IC IC ω (affine a b ha) := by
  intro q
  induction q using OnePoint.rec with
  | infty => exact affine_analytic_infty a b ha
  | coe z =>
    have hy : affine a b ha (z : OnePoint ℂ) ∈ finiteChart.source := by
      rw [affine_coe]
      exact finite_coe_source _
    apply WPNativeComplexCover.manifold_of_expression (affine a b ha)
      finiteChart finite_mem_atlas finiteChart finite_mem_atlas (z : OnePoint ℂ)
      (finite_coe_source z) hy (affine a b ha).continuous.continuousAt
    simp only [finiteChart_symm_apply, affine_coe, finiteChart_coe]
    exact (contDiffAt_const.mul contDiffAt_id).add contDiffAt_const

theorem affine_symm (a b : ℂ) (ha : a ≠ 0) :
    ((affine a b ha).symm : OnePoint ℂ → OnePoint ℂ) = affine a⁻¹ (-(b / a)) (inv_ne_zero ha) := by
  funext q
  apply (affine a b ha).injective
  rw [(affine a b ha).apply_symm_apply]
  induction q using OnePoint.rec with
  | infty => simp only [affine_infty]
  | coe z =>
    rw [affine_coe, affine_coe, OnePoint.coe_eq_coe]
    field_simp [ha] <;> ring

abbrev SphereAut := Diffeomorph IC IC (OnePoint ℂ) (OnePoint ℂ) ω

def reciprocalAut : SphereAut where
  toEquiv := reciprocal.toEquiv
  contMDiff_toFun := reciprocal_analytic
  contMDiff_invFun := by
    change ContMDiff IC IC ω (reciprocal.symm : OnePoint ℂ → OnePoint ℂ)
    rw [reciprocal_symm]
    exact reciprocal_analytic

def affineAut (a b : ℂ) (ha : a ≠ 0) : SphereAut where
  toEquiv := (affine a b ha).toEquiv
  contMDiff_toFun := affine_analytic a b ha
  contMDiff_invFun := by
    change ContMDiff IC IC ω ((affine a b ha).symm : OnePoint ℂ → OnePoint ℂ)
    rw [affine_symm]
    exact affine_analytic _ _ _

end Bolza.R2EOctagonBelyiSide.SphereAffine
