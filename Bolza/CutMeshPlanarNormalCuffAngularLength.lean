/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Mathlib.Topology.UnitInterval
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.CutMeshPlanarNormalCuffAngularLength

open Set
open scoped BigOperators

/-- Length traversed in a lifted cuff interval by the angular coordinate. -/
def traversed (a b x : ℝ) : ℝ := max 0 (min b x - a)

theorem traversed_monotone (a b : ℝ) : Monotone (traversed a b) :=
  fun _ _ h => max_le_max le_rfl (sub_le_sub_right (min_le_min_left _ h) _)

theorem traversed_continuous (a b : ℝ) : Continuous (traversed a b) :=
  continuous_const.max ((continuous_const.min continuous_id).sub continuous_const)

theorem traversed_strict_iff {a b x y : ℝ} (hab : a < b) (hxy : x < y) :
    traversed a b x < traversed a b y ↔ x < b ∧ a < y := by
  constructor
  · intro h
    refine ⟨lt_of_not_ge fun hx => ?_, lt_of_not_ge fun hy => ?_⟩
    · have he : traversed a b x = traversed a b y := by
        rw [traversed, traversed, min_eq_left hx, min_eq_left (hx.trans hxy.le)]
      exact h.ne he
    · have hz (z : ℝ) (hz : z ≤ a) : traversed a b z = 0 := by
        rw [traversed, max_eq_left (sub_nonpos.mpr ((min_le_right _ _).trans hz))]
      exact h.ne ((hz x (hxy.le.trans hy)).trans (hz y hy).symm)
  · rintro ⟨hx, hy⟩
    have hm : a < min b y := lt_min_iff.mpr ⟨hab, hy⟩
    rw [traversed, traversed, min_eq_right hx.le, max_eq_right (sub_nonneg.mpr hm.le)]
    exact max_lt_iff.mpr ⟨sub_pos.mpr hm, sub_lt_sub_right (lt_min_iff.mpr ⟨hx, hxy⟩) a⟩

variable {ι : Type*} [Fintype ι] [Nonempty ι]

theorem cuff_total_length_pos (a b : ι → unitInterval) (hab : ∀ i, a i < b i) :
    0 < ∑ i, ((b i).val - (a i).val) :=
  Finset.sum_pos (fun i _ => sub_pos.mpr (hab i)) Finset.univ_nonempty

theorem traversed_le_interval_length (a b x : unitInterval) (hab : a < b) :
    traversed a.val b.val x.val ≤ b.val - a.val :=
  max_le (sub_nonneg.mpr hab.le) (sub_le_sub_right (min_le_left _ _) _)

/-- On the inner circle retain length only along the marked cuff arcs.
A run of intervening forest pieces therefore has a single inner mark. -/
def cuffAngle (a b : ι → unitInterval) (hab : ∀ i, a i < b i) (x : unitInterval) : unitInterval :=
  ⟨(∑ i, traversed (a i).val (b i).val x.val) / (∑ i, ((b i).val - (a i).val)),
    div_nonneg (Finset.sum_nonneg fun _ _ => le_max_left _ _) (cuff_total_length_pos a b hab).le,
    (div_le_one (cuff_total_length_pos a b hab)).mpr
      (Finset.sum_le_sum fun i _ => traversed_le_interval_length (a i) (b i) x (hab i))⟩

theorem cuffAngle_continuous (a b : ι → unitInterval) (hab : ∀ i, a i < b i) :
    Continuous (cuffAngle a b hab) := by
  have hs : Continuous (fun x : unitInterval => ∑ i, traversed (a i).val (b i).val x.val) :=
    continuous_finsetSum Finset.univ fun i _ =>
      (traversed_continuous (a i).val (b i).val).comp continuous_subtypeVal
  exact (hs.div_const _).subtype_mk _

theorem cuffAngle_monotone (a b : ι → unitInterval) (hab : ∀ i, a i < b i) :
    Monotone (cuffAngle a b hab) := by
  intro x y h
  exact div_le_div_of_nonneg_right
    (Finset.sum_le_sum fun i _ => traversed_monotone (a i).val (b i).val h) (cuff_total_length_pos a b hab).le

theorem cuffAngle_zero (a b : ι → unitInterval) (hab : ∀ i, a i < b i) :
    cuffAngle a b hab 0 = 0 := by
  apply Subtype.ext
  change (∑ i, traversed (a i).val (b i).val 0) / _ = 0
  have hz (i : ι) : traversed (a i).val (b i).val 0 = 0 := by
    rw [traversed, min_eq_right (b i).property.1, max_eq_left (sub_nonpos.mpr (a i).property.1)]
  simp only [hz, Finset.sum_const_zero, zero_div]

theorem cuffAngle_one (a b : ι → unitInterval) (hab : ∀ i, a i < b i) :
    cuffAngle a b hab 1 = 1 := by
  apply Subtype.ext
  change (∑ i, traversed (a i).val (b i).val 1) / _ = 1
  have ho (i : ι) : traversed (a i).val (b i).val 1 = (b i).val - (a i).val := by
    rw [traversed, min_eq_left (b i).property.2]
    exact max_eq_right (sub_nonneg.mpr (show (a i).val ≤ (b i).val from (hab i).le))
  simp only [ho, div_self (cuff_total_length_pos a b hab).ne']

/-- Exactly the ordered pairs with no cuff interval crossed collapse
to one inner mark. The circular period endpoints are compared later. -/
theorem cuffAngle_eq_iff (a b : ι → unitInterval) (hab : ∀ i, a i < b i)
    {x y : unitInterval} (hxy : x < y) :
    cuffAngle a b hab x = cuffAngle a b hab y ↔ ∀ i, b i ≤ x ∨ y ≤ a i := by
  constructor
  · intro he i
    by_contra! hn
    have hlt : traversed (a i).val (b i).val x.val < traversed (a i).val (b i).val y.val :=
      (traversed_strict_iff (hab i) hxy).mpr hn
    have hs : (∑ j, traversed (a j).val (b j).val x.val) <
        (∑ j, traversed (a j).val (b j).val y.val) :=
      Finset.sum_lt_sum (fun j _ => traversed_monotone (a j).val (b j).val hxy.le)
        ⟨i, Finset.mem_univ i, hlt⟩
    have hc : cuffAngle a b hab x < cuffAngle a b hab y :=
      div_lt_div_of_pos_right hs (cuff_total_length_pos a b hab)
    exact hc.ne he
  · intro hall
    apply Subtype.ext
    change (∑ i, traversed (a i).val (b i).val x.val) / _ =
      (∑ i, traversed (a i).val (b i).val y.val) / _
    apply congrArg (fun z : ℝ => z / (∑ i, ((b i).val - (a i).val)))
    apply Finset.sum_congr rfl
    intro i _
    apply le_antisymm (traversed_monotone (a i).val (b i).val hxy.le)
    apply le_of_not_gt
    intro h
    have hs := (traversed_strict_iff (hab i) hxy).mp h
    exact (hall i).elim hs.1.not_ge hs.2.not_ge

end Bolza.CutMeshPlanarNormalCuffAngularLength
