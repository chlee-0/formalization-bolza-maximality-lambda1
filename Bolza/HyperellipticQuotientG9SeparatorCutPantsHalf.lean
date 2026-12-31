/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.HyperellipticQuotientG9SeparatorCutSquareTorus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.HyperellipticQuotientG9SeparatorCutPantsHalf

open Set Topology
open Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsCircleInterval (circlePoint circlePoint_period circle_interval_inj_left)
open HyperellipticQuotientG9SeparatorCutSquareTorus
open HyperellipticQuotientG9SeparatorTorusArcs (near near_range)

/-- Each half of the cut cylinder is a rectangle with one notch in
its lower edge. The cylinder coordinate is half the first coordinate. -/
def half : Set (ℝ × ℝ) :=
  {p | p.1 ∈ Icc 0 2 ∧ p.2 ∈ Icc 0 1 ∧ ((1 / 2 : ℝ) ≤ |p.1 - 1| ∨ 1 / 2 ≤ p.2)}

theorem half_compact : IsCompact half := by
  have hc : IsClosed half :=
    (isClosed_Icc.preimage continuous_fst).inter ((isClosed_Icc.preimage continuous_snd).inter
      ((isClosed_le continuous_const (continuous_fst.sub continuous_const).abs).union
        (isClosed_le continuous_const continuous_snd)))
  exact (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset hc
    (fun _ hp => ⟨hp.1, hp.2.1⟩)

/-- Two semicircles start at the center of the omitted angular interval
and reach the antipodal point by opposite routes. -/
def angleReal (b : Bool) (y : ℝ) : ℝ := if b then 3 / 4 + y / 2 else 3 / 4 - y / 2

theorem angleReal_continuous (b : Bool) : Continuous (angleReal b) := by
  cases b
  · exact continuous_const.sub (continuous_id.div_const 2)
  · exact continuous_const.add (continuous_id.div_const 2)

theorem angleReal_false_mem {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    angleReal false y ∈ Icc (1 / 4 : ℝ) (3 / 4) := by
  change 1 / 4 ≤ 3 / 4 - y / 2 ∧ 3 / 4 - y / 2 ≤ 3 / 4
  exact ⟨by linarith [hy.2], by linarith [hy.1]⟩

theorem angleReal_true_mem {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    angleReal true y ∈ Icc (3 / 4 : ℝ) (1 / 4 + 1) := by
  change 3 / 4 ≤ 3 / 4 + y / 2 ∧ 3 / 4 + y / 2 ≤ 1 / 4 + 1
  exact ⟨by linarith [hy.1], by linarith [hy.2]⟩

private theorem plus_shift (y : ℝ) :
    circlePoint (angleReal true y) = circlePoint (-1 / 4 + y / 2) := by
  have h : angleReal true y = (-1 / 4 + y / 2) + 1 := by
    change 3 / 4 + y / 2 = (-1 / 4 + y / 2) + 1
    linarith
  rw [h, circlePoint_period]

/-- Both angular charts detect the same notch height in the omitted rectangle. -/
theorem angle_near_iff (b : Bool) {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    circlePoint (angleReal b y) ∈ range near ↔ (1 / 2 : ℝ) ≤ y := by
  rw [near_range]
  cases b
  · change circlePoint (3 / 4 - y / 2) ∈ circlePoint '' Icc 0 (1 / 2) ↔ _
    constructor
    · rintro ⟨r, hr, he⟩
      have hs : r ∈ Icc (0 : ℝ) (3 / 4) := ⟨hr.1, le_trans hr.2 (by norm_num)⟩
      have ht : 3 / 4 - y / 2 ∈ Icc (0 : ℝ) (3 / 4) :=
        ⟨by linarith [hy.2], by linarith [hy.1]⟩
      have h := circle_interval_inj_left (by norm_num : (3 / 4 : ℝ) < 0 + 1) hs ht he
      linarith [hr.2]
    · intro h
      exact ⟨3 / 4 - y / 2, ⟨by linarith [hy.2], by linarith⟩, rfl⟩
  · rw [plus_shift]
    constructor
    · rintro ⟨r, hr, he⟩
      have hs : r ∈ Icc (-1 / 4 : ℝ) (1 / 2) := ⟨by linarith [hr.1], hr.2⟩
      have ht : -1 / 4 + y / 2 ∈ Icc (-1 / 4 : ℝ) (1 / 2) :=
        ⟨by linarith [hy.1], by linarith [hy.2]⟩
      have h := circle_interval_inj_left (by norm_num : (1 / 2 : ℝ) < -1 / 4 + 1) hs ht he
      linarith [hr.1]
    · intro h
      exact ⟨-1 / 4 + y / 2, ⟨by linarith, by linarith [hy.2]⟩, rfl⟩

private theorem radial_iff (x : ℝ) :
    x / 2 ∉ Ioo (1 / 4 : ℝ) (3 / 4) ↔ (1 / 2 : ℝ) ≤ |x - 1| := by
  rw [le_abs']
  change ¬ (1 / 4 < x / 2 ∧ x / 2 < 3 / 4) ↔ x - 1 ≤ -(1 / 2) ∨ 1 / 2 ≤ x - 1
  constructor
  · intro h
    by_cases hlo : x / 2 ≤ 1 / 4
    · exact Or.inl (by linarith)
    · have hhi : 3 / 4 ≤ x / 2 := le_of_not_gt (fun hh => h ⟨lt_of_not_ge hlo, hh⟩)
      exact Or.inr (by linarith)
  · rintro (h | h) ⟨hlo, hhi⟩ <;> linarith

theorem mem_cutPants_iff (b : Bool) (x : unitInterval) {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    (x, circlePoint (angleReal b y)) ∈ cutPants ↔ (2 * x.val, y) ∈ half := by
  change (x.val ∉ Ioo (1 / 4 : ℝ) (3 / 4) ∨
    circlePoint (angleReal b y) ∈ range near) ↔
    ((2 * x.val) ∈ Icc (0 : ℝ) 2 ∧ y ∈ Icc (0 : ℝ) 1 ∧
      ((1 / 2 : ℝ) ≤ |2 * x.val - 1| ∨ 1 / 2 ≤ y))
  have hx : 2 * x.val ∈ Icc (0 : ℝ) 2 :=
    ⟨by linarith [x.property.1], by linarith [x.property.2]⟩
  have hr := radial_iff (2 * x.val)
  rw [show (2 * x.val) / 2 = x.val by linarith] at hr
  rw [hr, angle_near_iff b hy, and_iff_right hx, and_iff_right hy]

private def radial (p : half) : unitInterval :=
  ⟨p.val.1 / 2, by
    have hx := p.property.1
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩⟩

/-- Insert one closed half into the cut cylinder. -/
@[no_expose] def halfIn (b : Bool) : C(half, cutPants) := by
  have hv : Continuous (fun p : half => p.val) := continuous_subtypeVal
  have hr : Continuous radial := (hv.fst.div_const 2).subtype_mk _
  have ha : Continuous (fun p : half => circlePoint (angleReal b p.val.2)) :=
    (AddCircle.continuous_mk' (1 : ℝ)).comp ((angleReal_continuous b).comp hv.snd)
  have hm (p : half) : (radial p, circlePoint (angleReal b p.val.2)) ∈ cutPants := by
    apply (mem_cutPants_iff b (radial p) p.property.2.1).mpr
    have h : 2 * (radial p).val = p.val.1 := by
      change 2 * (p.val.1 / 2) = p.val.1
      linarith
    rw [h]
    exact p.property
  exact ⟨fun p => ⟨(radial p, circlePoint (angleReal b p.val.2)), hm p⟩,
    (hr.prodMk ha).subtype_mk hm⟩

theorem halfIn_val (b : Bool) (p : half) :
    ((halfIn b p).val.1.val, (halfIn b p).val.2) =
      (p.val.1 / 2, circlePoint (angleReal b p.val.2)) := by
  unfold halfIn radial
  rfl

end Bolza.HyperellipticQuotientG9SeparatorCutPantsHalf
