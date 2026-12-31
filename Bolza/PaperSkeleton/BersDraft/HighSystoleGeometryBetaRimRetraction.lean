/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaPartitionModel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaRimRetraction

open Set Metric
open ThinPartFermi (Plane)
open TorusTwoHoledGeomMinimum (fourHoledRegion)
open TorusTwoHoledCutModelBoundary (interior_iff)
open HighSystoleGeometryBetaPartitionModel

private def radialSize (b : Bool) (p : Plane) : ℝ :=
  max (max (p.1 / (partitionCenter b + 2)) (-p.1 / (2 - partitionCenter b))) (|p.2| / 2)

private theorem right_pos (b : Bool) : 0 < partitionCenter b + 2 := by
  cases b <;> norm_num [partitionCenter]

private theorem left_pos (b : Bool) : 0 < 2 - partitionCenter b := by
  cases b <;> norm_num [partitionCenter]

private theorem pos_radialSize (b : Bool) (p : Plane) (hp : p ≠ 0) : 0 < radialSize b p := by
  by_cases hy : p.2 = 0
  · have hx : p.1 ≠ 0 := fun h => hp (Prod.ext h hy)
    rcases lt_or_gt_of_ne hx with hn | hpos
    · exact (div_pos (neg_pos.mpr hn) (left_pos b)).trans_le
        ((le_max_right _ _).trans (le_max_left _ _))
    · exact (div_pos hpos (right_pos b)).trans_le ((le_max_left _ _).trans (le_max_left _ _))
  · exact (div_pos (abs_pos.mpr hy) (by norm_num)).trans_le (le_max_right _ _)

private theorem continuous_radialSize (b : Bool) : Continuous (radialSize b) :=
  ((continuous_fst.div_const _).max (continuous_fst.neg.div_const _)).max
    (continuous_snd.abs.div_const _)

private theorem radialSize_smul (b : Bool) (p : Plane) (r : ℝ) (hr : 0 ≤ r) :
    radialSize b (r • p) = r * radialSize b p := by
  unfold radialSize
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, ← mul_neg, abs_mul, abs_of_nonneg hr,
    mul_div_assoc, mul_max_of_nonneg _ _ hr]

private theorem radialSize_le_one (b : Bool) (p : Plane) :
    radialSize b p ≤ 1 ↔ p ∈ partitionBox b := by
  rw [partitionBox, closed_square_eq, radialSize, max_le_iff, max_le_iff,
    div_le_iff₀ (right_pos b), div_le_iff₀ (left_pos b), div_le_iff₀ (by norm_num : (0 : ℝ) < 2),
    one_mul, one_mul, one_mul, abs_le]
  change ((p.1 ≤ partitionCenter b + 2 ∧ -p.1 ≤ 2 - partitionCenter b) ∧
    (-2 ≤ p.2 ∧ p.2 ≤ 2)) ↔
    ((partitionCenter b - 2 ≤ p.1 ∧ p.1 ≤ partitionCenter b + 2) ∧
      (-2 ≤ p.2 ∧ p.2 ≤ 2))
  exact ⟨fun h => ⟨⟨by linarith only [h.1.2], h.1.1⟩, h.2⟩,
    fun h => ⟨⟨h.1.2, by linarith only [h.1.1]⟩, h.2⟩⟩

private theorem radialSize_lt_one (b : Bool) (p : Plane) :
    radialSize b p < 1 ↔ p ∈ interior (partitionBox b) := by
  rw [partition_open_eq, radialSize, max_lt_iff, max_lt_iff,
    div_lt_iff₀ (right_pos b), div_lt_iff₀ (left_pos b), div_lt_iff₀ (by norm_num : (0 : ℝ) < 2),
    one_mul, one_mul, one_mul, abs_lt]
  change ((p.1 < partitionCenter b + 2 ∧ -p.1 < 2 - partitionCenter b) ∧
    (-2 < p.2 ∧ p.2 < 2)) ↔
    ((partitionCenter b - 2 < p.1 ∧ p.1 < partitionCenter b + 2) ∧
      (-2 < p.2 ∧ p.2 < 2))
  exact ⟨fun h => ⟨⟨by linarith only [h.1.2], h.1.1⟩, h.2⟩,
    fun h => ⟨⟨h.1.2, by linarith only [h.1.1]⟩, h.2⟩⟩

private theorem radialSize_eq_one (b : Bool) (p : Plane) :
    radialSize b p = 1 ↔ p ∈ frontier (partitionBox b) := by
  have hc : IsClosed (partitionBox b) := isClosed_closedBall
  rw [hc.frontier_eq, mem_sdiff, ← radialSize_le_one, ← radialSize_lt_one]
  refine ⟨fun h => ?_, fun h => le_antisymm h.1 (le_of_not_gt h.2)⟩
  rw [h]
  exact ⟨le_rfl, lt_irrefl _⟩

private theorem interior_point_ne_origin (p : interior fourHoledRegion) : p.val ≠ 0 := by
  intro h
  have hp := (interior_iff p.val).mp p.property
  have hn := hp.2.2.1
  rw [h, norm_zero] at hn
  norm_num at hn

/-- Radial projection away from the middle hole retracts the model
interior onto either of its partition rims. -/
theorem exists_rim_retraction (b : Bool) :
    ∃ F : C(↥(interior fourHoledRegion), ↥(frontier (partitionBox b))),
      ∀ p : interior fourHoledRegion, p.val ∈ frontier (partitionBox b) → (F p).val = p.val := by
  let r (p : interior fourHoledRegion) := radialSize b p.val
  have hr (p : interior fourHoledRegion) : 0 < r p :=
    pos_radialSize b p.val (interior_point_ne_origin p)
  let f (p : interior fourHoledRegion) : Plane := (r p)⁻¹ • p.val
  have hf : Continuous f :=
    (((continuous_radialSize b).comp continuous_subtypeVal).inv₀ (fun p => (hr p).ne')).smul
      continuous_subtypeVal
  have hF (p : interior fourHoledRegion) : f p ∈ frontier (partitionBox b) := by
    apply (radialSize_eq_one b _).mp
    change radialSize b ((r p)⁻¹ • p.val) = 1
    rw [radialSize_smul _ _ _ (inv_nonneg.mpr (hr p).le)]
    exact inv_mul_cancel₀ (hr p).ne'
  refine ⟨⟨fun p => ⟨f p, hF p⟩, hf.subtype_mk _⟩, fun p hp => ?_⟩
  have h := (radialSize_eq_one b p.val).mpr hp
  change (radialSize b p.val)⁻¹ • p.val = p.val
  rw [h, inv_one, one_smul]

end Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaRimRetraction
