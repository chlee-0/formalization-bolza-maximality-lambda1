/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.R2EOctagonBelyiSide.NormalizedChart
public import Bolza.AnalyticAtlas
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.NormNum

/-! Ordinary inverse germs of the fourth-power map in the actual curve atlas. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.R2EOctagonBelyiSide.CurveOrdinaryGerm

open Set Filter Topology GluedCurve CurveAtlas
open scoped ContDiff Manifold
open Bolza.R2CCyclicCoverIdentification (betaC betaC_first betaC_infinity affine_square)
open Bolza.R2EOctagonBelyiSide.NormalizedMap (branchValues)
open Bolza.R2EOctagonBelyiSide.SphereComplex (finiteChart finiteChart_coe finiteChart_symm_apply)
open Bolza.R2EOctagonBelyiSide.NormalizedChart (finiteChart_atlas finiteChart_mem)

local notation "IC" => 𝓘(ℂ)

private theorem ordinary_affine (p : Space) (hp : betaC p ∈ branchValuesᶜ) :
    ∃ a : Affine, p = inclusion false a ∧ a.val.1 ≠ 0 ∧ a.val.2 ≠ 0 := by
  rcases point_cases p with ⟨a, rfl⟩ | rfl
  · have h0 : a.val.1 ^ 4 ≠ 0 := by
      intro he
      apply hp
      rw [betaC_first, he]
      exact Or.inl rfl
    have h1 : a.val.1 ^ 4 ≠ 1 := by
      intro he
      apply hp
      rw [betaC_first, he]
      exact Or.inr (Or.inl rfl)
    have hx : a.val.1 ≠ 0 := fun he => h0 (by rw [he]; norm_num)
    have hy : a.val.2 ≠ 0 := by
      intro he
      have hs := affine_square a
      rw [he, zero_pow (by norm_num : 2 ≠ 0)] at hs
      exact mul_ne_zero hx (sub_ne_zero.mpr h1) hs.symm
    exact ⟨a, rfl, hx, hy⟩
  · exact (hp (by rw [betaC_infinity]; exact Or.inr (Or.inr rfl))).elim

private theorem graph_beta_formula (a : Affine) (hy : a.val.2 ≠ 0)
    {p : Space} (hp : p ∈ (chart false (.graph a hy)).source) :
    betaC p = (↑((chart false (.graph a hy) p) ^ 4) : OnePoint ℂ) := by
  let k := Kind.graph a hy
  let d := chart false k
  have htarget : d.target = (parameters k : Set ℂ) := chart_target false k
  have hw : d p ∈ parameters k := by
    change d p ∈ (parameters k : Set ℂ)
    rw [← htarget]
    exact d.map_source hp
  have hi := chart_inverse false k (d p) hw
  have he := (congrArg betaC ((d.left_inv hp).symm.trans hi)).trans
    (betaC_first ⟨parameter k (d p), parameter_on_curve k (d p) hw⟩)
  exact he

private theorem graph_center (a : Affine) (hy : a.val.2 ≠ 0) :
    ∃ h : inclusion false a ∈ (chart false (.graph a hy)).source,
      chart false (.graph a hy) (inclusion false a) = a.val.1 := by
  have ha : a ∈ locus (.graph a hy) := (UnbranchedChart.center_mem _ _ a.property hy).2
  refine ⟨?_, ?_⟩
  · rw [chart_source]
    exact ⟨a, ha, rfl⟩
  · rw [chart_apply]
    exact affine_at (.graph a hy) ⟨a, ha⟩

theorem betaC_analyticAt_ordinary (p : Space) (hp : betaC p ∈ branchValuesᶜ) :
    ContMDiffAt IC IC ω betaC p := by
  obtain ⟨a, rfl, _, hy⟩ := ordinary_affine p hp
  obtain ⟨ha, _⟩ := graph_center a hy
  let p := inclusion false a
  let d := chart false (.graph a hy)
  let f : ℂ → ℂ := fun z => z ^ 4
  have hd : ContMDiffAt IC IC ω d p :=
    contMDiffAt_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas (chart_mem false _)) ha
  have hpow : ContDiffAt ℂ ω f (d p) := contDiffAt_id.pow 4
  have hfd : ContMDiffAt IC IC ω (f ∘ d) p := hpow.contMDiffAt.comp p hd
  have ht : f (d p) ∈ finiteChart.target := by
    simpa only [finiteChart_coe] using finiteChart.map_source (finiteChart_mem (f (d p)))
  have hc : ContMDiffAt IC IC ω finiteChart.symm (f (d p)) :=
    contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas finiteChart_atlas) ht
  apply (hc.comp p hfd).congr_of_eventuallyEq
  filter_upwards [d.open_source.mem_nhds ha] with q hq
  change betaC q = finiteChart.symm (f (d q))
  exact (graph_beta_formula a hy hq).trans (finiteChart_symm_apply (f (d q))).symm

theorem betaC_left_inverse_germ (p : Space) (hp : betaC p ∈ branchValuesᶜ) :
    ∃ s : OnePoint ℂ → Space, ContMDiffAt IC IC ω s (betaC p) ∧
      (s ∘ betaC) =ᶠ[𝓝 p] id := by
  obtain ⟨a, rfl, hx, hy⟩ := ordinary_affine p hp
  obtain ⟨ha, hva⟩ := graph_center a hy
  let d := chart false (.graph a hy)
  let f : ℂ → ℂ := fun w => w ^ 4
  have hf : AnalyticAt ℂ f a.val.1 := analyticAt_id.pow 4
  have hf' : deriv f a.val.1 ≠ 0 := by
    change deriv (fun w : ℂ => w ^ 4) a.val.1 ≠ 0
    rw [deriv_pow_field]
    exact mul_ne_zero (by norm_num) (pow_ne_zero _ hx)
  let g := hf.hasStrictDerivAt.localInverse _ _ _ hf'
  have hg : AnalyticAt ℂ g (f a.val.1) := hf.analyticAt_localInverse hf'
  have hgleft : ∀ᶠ w in 𝓝 a.val.1, g (f w) = w :=
    hf.hasStrictDerivAt.eventually_left_inverse hf'
  let s : OnePoint ℂ → Space := d.symm ∘ g ∘ finiteChart
  have hv : finiteChart (betaC (inclusion false a)) = f a.val.1 := by
    rw [betaC_first, finiteChart_coe]
  have hgv : g (finiteChart (betaC (inclusion false a))) = a.val.1 := by
    rw [hv]
    exact hgleft.self_of_nhds
  have hfin : ContMDiffAt IC IC ω finiteChart (betaC (inclusion false a)) := by
    apply contMDiffAt_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas finiteChart_atlas)
    rw [betaC_first]
    exact finiteChart_mem _
  have hd : ContMDiffAt IC IC ω d.symm (a.val.1) := by
    rw [← hva]
    exact contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas (chart_mem false _))
      (d.map_source ha)
  refine ⟨s, ?_, ?_⟩
  · have hg' : ContMDiffAt IC IC ω g (finiteChart (betaC (inclusion false a))) :=
      hv.symm ▸ hg.contDiffAt.contMDiffAt
    have hd' : ContMDiffAt IC IC ω d.symm (g (finiteChart (betaC (inclusion false a)))) := by
      rw [hgv]
      exact hd
    have hgf : ContMDiffAt IC IC ω (g ∘ finiteChart) (betaC (inclusion false a)) :=
      hg'.comp (betaC (inclusion false a)) hfin
    exact hd'.comp (betaC (inclusion false a)) hgf
  · have hcont : ContinuousAt d (inclusion false a) :=
      d.continuousOn.continuousAt (d.open_source.mem_nhds ha)
    have hh : ∀ᶠ q in 𝓝 (inclusion false a), g (f (d q)) = d q := by
      have hd' : Tendsto d (𝓝 (inclusion false a)) (𝓝 a.val.1) := by
        rw [← hva]
        exact hcont
      exact hd'.eventually hgleft
    filter_upwards [d.open_source.mem_nhds ha, hh] with q hq hqg
    change d.symm (g (finiteChart (betaC q))) = q
    rw [graph_beta_formula a hy hq, finiteChart_coe]
    change d.symm (g (f (d q))) = q
    rw [hqg, d.left_inv hq]

end Bolza.R2EOctagonBelyiSide.CurveOrdinaryGerm
