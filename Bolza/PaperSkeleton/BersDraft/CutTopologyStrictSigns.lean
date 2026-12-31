/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Topology.Baire.Lemmas
import Mathlib.Tactic.FunProp

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutTopologyStrictSigns

open Set Topology Metric

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [ContinuousAdd E] [ContinuousSMul ℝ E]

/-- An affine score that is nonzero at one point is nonzero on a dense set. -/
theorem dense_ne_zero_of_affine (f : E → ℝ)
    (haf : ∀ p q t, f ((1 - t) • p + t • q) = (1 - t) * f p + t * f q)
    {r : E} (hr : f r ≠ 0) : Dense {p | f p ≠ 0} := by
  apply dense_iff_inter_open.mpr
  intro U hU hne
  obtain ⟨p, hp⟩ := hne
  by_cases hfp : f p = 0
  · let l (s : ℝ) : E := (1 - s) • p + s • r
    have hc : Continuous l := by
      unfold l
      fun_prop
    have h0 : (0 : ℝ) ∈ l ⁻¹' U := by
      change l 0 ∈ U
      simpa [l] using hp
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp (hU.preimage hc) 0 h0
    have hs : δ / 2 ∈ Metric.ball (0 : ℝ) δ := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ)]
      exact half_lt_self hδ
    refine ⟨l (δ / 2), hball hs, ?_⟩
    change f ((1 - δ / 2) • p + (δ / 2) • r) ≠ 0
    rw [haf, hfp, mul_zero, zero_add]
    exact mul_ne_zero (half_pos hδ).ne' hr
  · exact ⟨p, hp, hfp⟩

/-- Near any point of the closure of the interior, take an interior point
where all scores are strict and the nonzero signs of the original point persist. -/
theorem exists_strict_signs_near [BaireSpace E] {ι : Type*} [Finite ι]
    (K : Set E) (f : ι → E → ℝ) (hc : ∀ i, Continuous (f i))
    (hd : ∀ i, Dense {p | f i p ≠ 0}) {y : E} (hy : y ∈ closure (interior K)) :
    ∃ q ∈ interior K, ∀ i, f i q ≠ 0 ∧ 0 ≤ f i q * f i y := by
  let I := {i : ι // f i y ≠ 0}
  let U := ⋂ i : I, {q | 0 < f i.val y * f i.val q}
  have hU : IsOpen U := isOpen_iInter_of_finite fun i =>
    isOpen_lt continuous_const (continuous_const.mul (hc i.val))
  have hyU : y ∈ U := mem_iInter.mpr fun i => mul_self_pos.mpr i.property
  have hn : (U ∩ interior K).Nonempty := mem_closure_iff.mp hy U hU hyU
  have hD : Dense (⋂ i, {p | f i p ≠ 0}) :=
    dense_iInter_of_isOpen (fun i => isOpen_ne_fun (hc i) continuous_const) hd
  obtain ⟨q, hq, hqD⟩ := hD.inter_open_nonempty (U ∩ interior K) (hU.inter isOpen_interior) hn
  refine ⟨q, hq.2, fun i => ⟨mem_iInter.mp hqD i, ?_⟩⟩
  by_cases hi : f i y = 0
  · rw [hi, mul_zero]
  · have h : 0 < f i y * f i q := mem_iInter.mp hq.1 ⟨i, hi⟩
    rw [mul_comm]
    exact h.le

end Bolza.PaperSkeleton.BersDraft.CutTopologyStrictSigns
