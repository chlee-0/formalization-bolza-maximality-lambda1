/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.BranchProjection
public import Bolza.ThinPartOctahedralRamification
import Mathlib.Analysis.Analytic.Order

/-! The cone arguments in the actual complex charts of the Bolza curve. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.NativeChamberCurveRamification

open Filter Topology
open GluedCurve CurveAtlas BranchProjection
open ThinPartOctahedralRamification (face edge vertex face_order edge_order
  vertex_order_zero vertex_order_root)
open ThinPartVertexDensityFactor (A B)

private theorem vertex_factor {r : ℂ} (ha : AnalyticAt ℂ vertex r)
    (ho : analyticOrderAt vertex r = 4) :
    ∃ q : ℂ → ℂ, AnalyticAt ℂ q 0 ∧ q 0 ≠ 0 ∧
      ∀ᶠ w in 𝓝 (0 : ℂ), vertex (r + w ^ 2) = w ^ 8 * q w := by
  obtain ⟨v, hv, hv0, hfact⟩ :=
    (ha.analyticOrderAt_eq_natCast (n := 4)).mp (by simpa using ho)
  let base : ℂ → ℂ := fun w => r + w ^ 2
  have hb : AnalyticAt ℂ base 0 := by dsimp [base]; fun_prop
  have hc : base 0 = r := by simp [base]
  have ht : Tendsto base (𝓝 0) (𝓝 r) := by
    rw [← hc]
    exact hb.continuousAt
  refine ⟨v ∘ base, (show AnalyticAt ℂ v (base 0) by rwa [hc]).comp hb,
    by simpa only [Function.comp_apply, hc] using hv0, ?_⟩
  filter_upwards [ht.eventually hfact] with w hw
  simpa [base, smul_eq_mul, ← pow_mul] using hw

/-- The vertex argument in the actual finite chart at zero has order eight. -/
theorem vertex_at_zero :
    ∃ q : ℂ → ℂ, AnalyticAt ℂ q 0 ∧ q 0 ≠ 0 ∧
      ∀ᶠ w in 𝓝 (0 : ℂ),
        branch ((chart false .zero).symm w) = ((w ^ 2 : ℂ) : OnePoint ℂ) ∧
        vertex (w ^ 2) = w ^ 8 * q w := by
  obtain ⟨q, hq, hq0, hfact⟩ := vertex_factor vertex_order_zero.1 vertex_order_zero.2
  refine ⟨q, hq, hq0, ?_⟩
  filter_upwards [(parameters .zero).isOpen.mem_nhds BranchChart.zero_in_domain, hfact]
    with w hw h
  exact ⟨zero_branch_parameter w hw, by simpa only [zero_add] using h⟩

/-- Each actual finite-root chart also gives order eight. -/
theorem vertex_at_root {r : ℂ} (hr : r ^ 4 = 1) :
    ∃ q : ℂ → ℂ, AnalyticAt ℂ q 0 ∧ q 0 ≠ 0 ∧
      ∀ᶠ w in 𝓝 (0 : ℂ),
        branch ((chart false (.root r hr)).symm w) = ((r + w ^ 2 : ℂ) : OnePoint ℂ) ∧
        vertex (r + w ^ 2) = w ^ 8 * q w := by
  obtain ⟨q, hq, hq0, hfact⟩ := vertex_factor (vertex_order_root hr).1 (vertex_order_root hr).2
  refine ⟨q, hq, hq0, ?_⟩
  filter_upwards [(parameters (.root r hr)).isOpen.mem_nhds (FiniteBranch.zero_in_domain r hr),
    hfact] with w hw h
  exact ⟨root_branch_parameter r hr w hw, h⟩

/-- The genuine infinity chart uses the inverted sphere coordinate and gives
the same order-eight vertex germ. -/
theorem vertex_at_infinity :
    ∃ q : ℂ → ℂ, AnalyticAt ℂ q 0 ∧ q 0 ≠ 0 ∧
      ∀ᶠ w in 𝓝 (0 : ℂ),
        inversion (branch ((chart true .zero).symm w)) = ((w ^ 2 : ℂ) : OnePoint ℂ) ∧
        vertex (w ^ 2) = w ^ 8 * q w := by
  obtain ⟨q, hq, hq0, hfact⟩ := vertex_factor vertex_order_zero.1 vertex_order_zero.2
  refine ⟨q, hq, hq0, ?_⟩
  filter_upwards [(parameters .zero).isOpen.mem_nhds BranchChart.zero_in_domain, hfact]
    with w hw h
  exact ⟨infinity_branch_parameter w hw, by simpa only [zero_add] using h⟩

private theorem graph_factor (a : Affine) (hy : a.val.2 ≠ 0)
    {f : ℂ → ℂ} {m : ℕ} (hf : AnalyticAt ℂ f a.val.1)
    (ho : analyticOrderAt f a.val.1 = m) :
    ∃ q : ℂ → ℂ, AnalyticAt ℂ q a.val.1 ∧ q a.val.1 ≠ 0 ∧
      ∀ᶠ w in 𝓝 a.val.1,
        branch ((chart false (.graph a hy)).symm w) = (w : OnePoint ℂ) ∧
        f w = (w - a.val.1) ^ m * q w := by
  obtain ⟨q, hq, hq0, hfact⟩ := hf.analyticOrderAt_eq_natCast.mp ho
  have hc : a.val.1 ∈ parameters (.graph a hy) :=
    UnbranchedChart.center_in_domain _ _ a.property hy
  refine ⟨q, hq, hq0, ?_⟩
  filter_upwards [(parameters (.graph a hy)).isOpen.mem_nhds hc, hfact] with w hw h
  exact ⟨branch_parameter (.graph a hy) w hw, by simpa only [smul_eq_mul] using h⟩

theorem face_at_graph (a : Affine) (hy : a.val.2 ≠ 0) (hA : A a.val.1 = 0) :
    ∃ q : ℂ → ℂ, AnalyticAt ℂ q a.val.1 ∧ q a.val.1 ≠ 0 ∧
      ∀ᶠ w in 𝓝 a.val.1,
        branch ((chart false (.graph a hy)).symm w) = (w : OnePoint ℂ) ∧
        face w = (w - a.val.1) ^ 3 * q w :=
  graph_factor (m := 3) a hy (face_order hA).1 (by simpa using (face_order hA).2)

theorem edge_at_graph (a : Affine) (hy : a.val.2 ≠ 0) (hB : B a.val.1 = 0) :
    ∃ q : ℂ → ℂ, AnalyticAt ℂ q a.val.1 ∧ q a.val.1 ≠ 0 ∧
      ∀ᶠ w in 𝓝 a.val.1,
        branch ((chart false (.graph a hy)).symm w) = (w : OnePoint ℂ) ∧
        edge w = (w - a.val.1) ^ 2 * q w :=
  graph_factor (m := 2) a hy (edge_order hB).1 (by simpa using (edge_order hB).2)

end Bolza.NativeChamberCurveRamification

#print axioms Bolza.NativeChamberCurveRamification.vertex_at_zero
#print axioms Bolza.NativeChamberCurveRamification.vertex_at_root
#print axioms Bolza.NativeChamberCurveRamification.vertex_at_infinity
#print axioms Bolza.NativeChamberCurveRamification.face_at_graph
#print axioms Bolza.NativeChamberCurveRamification.edge_at_graph
