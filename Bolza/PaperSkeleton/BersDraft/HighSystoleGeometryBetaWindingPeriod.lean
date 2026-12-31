/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaBankWindingMap
public import Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaModelRim
import all Bolza.HyperellipticQuotientG9SeparatorSquareWord
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaWindingPeriod

open Set
open TorusTwoHoledGeomMinimum (fourHoledRegion)
open TorusTwoHoledCutModelBoundary
open HighSystoleGeometryBetaPartitionLabels HighSystoleGeometryBetaPartitionModel
open HighSystoleGeometryBetaModelRim HighSystoleGeometryBetaHoleRamps
open HighSystoleGeometryBetaBankWindingMap
open HyperellipticQuotientG9SeparatorSquareWord
open HyperellipticQuotientG9SeparatorTorusPieces (Square)

theorem inside_bank_is_inner {b : Bool} {i : Fin 4} (hi : insideBank b i) : i ≠ 0 := by
  intro h
  subst i
  rcases hi with h | h
  · exact (by decide +kernel : (0 : Fin 4) ≠ 2) h
  · cases b
    · exact (by decide +kernel : (0 : Fin 4) ≠ 1) h
    · exact (by decide +kernel : (0 : Fin 4) ≠ 3) h

private theorem inside_ramp_bounds {b : Bool} {i : Fin 4} (hi : insideBank b i) :
    partitionCenter b - 2 ≤ (modelCenter i).1 - 1 / 4 ∧
      (modelCenter i).1 + 1 / 4 ≤ partitionCenter b + 2 := by
  rcases hi with rfl | h
  · cases b <;> norm_num [partitionCenter, modelCenter]
  · subst i
    cases b <;> norm_num [partitionCenter, modelCenter]

private theorem outside_ramp_constant {b : Bool} {j : Fin 4} (hj : ¬ insideBank b j) :
    ∃ v : ℝ, (v = 0 ∨ v = 1) ∧
      ∀ x ∈ Icc (partitionCenter b - 2) (partitionCenter b + 2),
        (if j = 0 then 0 else holeRamp j x) = v := by
  fin_cases j
  · exact ⟨0, Or.inl rfl, fun _ _ => rfl⟩
  · cases b
    · exact (hj (Or.inr rfl)).elim
    · refine ⟨1, Or.inr rfl, fun x hx => ?_⟩
      change (if (1 : Fin 4) = 0 then (0 : ℝ) else holeRamp 1 x) = 1
      rw [if_neg (by decide +kernel : (1 : Fin 4) ≠ 0)]
      apply holeRamp_right
      have hl : (1 : ℝ) - 2 ≤ x := hx.1
      norm_num [modelCenter]
      linarith only [hl]
  · exact (hj (Or.inl rfl)).elim
  · cases b
    · refine ⟨0, Or.inl rfl, fun x hx => ?_⟩
      change (if (3 : Fin 4) = 0 then (0 : ℝ) else holeRamp 3 x) = 0
      rw [if_neg (by decide +kernel : (3 : Fin 4) ≠ 0)]
      apply holeRamp_left
      have hr : x ≤ (-1 : ℝ) + 2 := hx.2
      norm_num [modelCenter]
      linarith only [hr]
    · exact (hj (Or.inr rfl)).elim

private theorem affine_x_bounds (b : Bool) (q : Square) :
    (affinePoint b q).1 ∈ Icc (partitionCenter b-2) (partitionCenter b+2) := by
  have h := q.1.property
  change (partitionCenter b - 2 ≤ partitionCenter b - 2 + 4 * (q.1 : ℝ)) ∧
    (partitionCenter b - 2 + 4 * (q.1 : ℝ) ≤ partitionCenter b + 2)
  exact ⟨by linarith only [h.1], by linarith only [h.2]⟩

private theorem affine_y_bounds (b : Bool) (q : Square) : (affinePoint b q).2 ≤ 2 := by
  change -2 + 4 * (q.2 : ℝ) ≤ 2
  linarith only [q.2.property.2]

private theorem circle_one_zero : ((1 : ℝ) : UnitAddCircle) = 0 :=
  AddCircle.coe_period (1 : ℝ)

private theorem ramp_same_angle (a v : ℝ) (hv : v = 0 ∨ v = 1) :
    ((a - v : ℝ) : UnitAddCircle) = ((a - 1 : ℝ) : UnitAddCircle) := by
  rcases hv with rfl | rfl <;> simp only [AddCircle.coe_sub, circle_one_zero, AddCircle.coe_zero]

private theorem rel_trans {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    {a₀ a₁ a₂ : A} {b₀ b₁ b₂ : B} (R : A → B → Prop)
    {p : Path a₀ a₁} {q : Path a₁ a₂} {r : Path b₀ b₁} {s : Path b₁ b₂}
    (hp : ∀ t, R (p t) (r t)) (hq : ∀ t, R (q t) (s t)) :
    ∀ t, R ((p.trans q) t) ((r.trans s) t) := by
  intro t
  by_cases h : (t : ℝ) ≤ 1 / 2
  · rw [Path.trans_apply, dif_pos h, Path.trans_apply, dif_pos h]
    exact hp _
  · rw [Path.trans_apply, dif_neg h, Path.trans_apply, dif_neg h]
    exact hq _

/-- The test for the other cuff has a nonclosing real lift along the
selected rim. Its winding is a single turn around the inside bank. -/
theorem bank_winding_period (b : Bool) {i j : Fin 4}
    (hi : insideBank b i) (hj : ¬ insideBank b j) {x : fourHoledRegion} (p : Path x x)
    (hp : ∀ t, (p t).val = partitionLoop b t) :
    ∃ G : C(unitInterval, ℝ), G 1 = G 0 - 1 ∧
      ∀ t, (G t : UnitAddCircle) = bankWindingMap i j (inside_bank_is_inner hi) (p t) := by
  have hi₀ := inside_bank_is_inner hi
  let F := bankWindingMap i j hi₀
  obtain ⟨v, hv, hvx⟩ := outside_ramp_constant hj
  obtain ⟨hl, hr⟩ := inside_ramp_bounds hi
  let f (q : Square) : ℝ := holeRamp i (affinePoint b q).1 - 1
  have hf : Continuous f :=
    ((continuous_holeRamp i).comp (continuous_fst.comp (affinePoint_continuous b))).sub continuous_const
  have hramp : holeRamp i (partitionCenter b - 2 + 4 * 1) = 1 :=
    holeRamp_right i (by linarith only [hr])
  have hlamp : holeRamp i (partitionCenter b - 2 + 4 * 0) = 0 :=
    holeRamp_left i (by linarith only [hl])
  let top : Path (0 : ℝ) (-1) := (upper.map hf).cast (by
      change 0 = holeRamp i (partitionCenter b - 2 + 4 * 1) - 1
      rw [hramp, sub_self]) (by
      change -1 = holeRamp i (partitionCenter b - 2 + 4 * 0) - 1
      rw [hlamp, zero_sub])
  let r := (((Path.refl (0 : ℝ)).trans (Path.refl 0)).trans top).trans (Path.refl (-1))
  let R (q : Square) (u : ℝ) :=
    ∀ w : fourHoledRegion, w.val = affinePoint b q → (u : UnitAddCircle) = F w
  have hmid (q : Square) (w : fourHoledRegion) (hq : w.val = affinePoint b q) (hy : 0 ≤ w.val.2) :
      F w = ((f q : ℝ) : UnitAddCircle) := by
    have hy' : w.val.2 ≤ 3 := by rw [hq]; exact (affine_y_bounds b q).trans (by norm_num)
    rw [windingMap_upper_in_box i j hi₀ hy hy', bankDifference, hq, hvx _ (affine_x_bounds b q)]
    exact ramp_same_angle _ _ hv
  have h₀ (t : unitInterval) : R (lower t) ((Path.refl (0 : ℝ)) t) := by
    intro w hw
    have hy : w.val.2 ≤ 0 := by
      rw [hw]
      change (-2 : ℝ) + 4 * 0 ≤ 0
      norm_num
    change (0 : UnitAddCircle) = F w
    exact (windingMap_zero_below i j hi₀ hy).symm
  have h₁ (t : unitInterval) : R (right t) ((Path.refl (0 : ℝ)) t) := by
    intro w hw
    by_cases hy : 0 ≤ w.val.2
    · rw [hmid _ w hw hy]
      change ((0 : ℝ) : UnitAddCircle) =
        ((holeRamp i (partitionCenter b - 2 + 4 * 1) - 1 : ℝ) : UnitAddCircle)
      rw [hramp, sub_self]
    · change (0 : UnitAddCircle) = F w
      exact (windingMap_zero_below i j hi₀ (le_of_not_ge hy)).symm
  have h₂ (t : unitInterval) : R (upper t) (top t) := by
    intro w hw
    have hy : 0 ≤ w.val.2 := by
      rw [hw]
      change (0 : ℝ) ≤ -2 + 4 * 1
      norm_num
    exact (hmid _ w hw hy).symm
  have h₃ (t : unitInterval) : R (left t) ((Path.refl (-1 : ℝ)) t) := by
    intro w hw
    by_cases hy : 0 ≤ w.val.2
    · rw [hmid _ w hw hy]
      change ((-1 : ℝ) : UnitAddCircle) =
        ((holeRamp i (partitionCenter b - 2 + 4 * 0) - 1 : ℝ) : UnitAddCircle)
      rw [hlamp, zero_sub]
    · change -((1 : ℝ) : UnitAddCircle) = F w
      rw [circle_one_zero, neg_zero, windingMap_zero_below i j hi₀ (le_of_not_ge hy)]
  refine ⟨r.toContinuousMap, ?_, fun t => ?_⟩
  · change r 1 = r 0 - 1
    rw [r.target, r.source]
    norm_num
  · have hR := rel_trans R (rel_trans R (rel_trans R h₀ h₁) h₂) h₃ t
    exact hR (p t) (hp t)

end Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaWindingPeriod
