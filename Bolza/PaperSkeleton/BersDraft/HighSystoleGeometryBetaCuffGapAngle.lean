/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.CutMeshPlanarNormalCuffChamberPatch

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaCuffGapAngle

open Set Function
open CutMeshPlanarNormalCuffAngularLength CutMeshPlanarNormalCuffChamberPatch
open PeakMarkedChart.AnnularSlit (angle angle_eq_iff)

variable {ι : Type*} [Fintype ι] [Nonempty ι]
variable (a b : ι → unitInterval) (hab : ∀ i, a i < b i)

theorem cuffAngle_right_ne_zero (i : ι) : cuffAngle a b hab (b i) ≠ 0 := by
  intro he
  have hh : (0 : unitInterval) < b i :=
    (show (0 : unitInterval) ≤ a i from (a i).property.1).trans_lt (hab i)
  have hg : cuffAngle a b hab 0 = cuffAngle a b hab (b i) :=
    (cuffAngle_zero a b hab).trans he.symm
  rcases (cuffAngle_eq_iff a b hab hh).mp hg i with hi | hi
  · exact hh.not_ge hi
  · exact (hab i).not_ge hi

/-- Distinct right endpoints label distinct collapsed gaps on the
cap circle, including the one containing the angular slit. -/
theorem cuff_gap_angles_injective (hd : ∀ i j, i ≠ j → b i ≤ a j ∨ b j ≤ a i) :
    Injective (fun i => angle (cuffAngle a b hab (b i))) := by
  have hlt (i j : ι) (hij : b i < b j) :
      angle (cuffAngle a b hab (b i)) ≠ angle (cuffAngle a b hab (b j)) := by
    intro he
    rcases (cuff_chamber_inner_fibre a b hab hij).mp he with h | h
    · exact (h j).elim hij.not_ge (hab j).not_ge
    · exact cuffAngle_right_ne_zero a b hab i h.1
  intro i j he
  by_contra hn
  rcases hd i j hn with h | h
  · exact hlt i j (h.trans_lt (hab j)) he
  · exact hlt j i (h.trans_lt (hab i)) he.symm

/-- Every parameter in a closed gap has the angle of one right
endpoint. The gap before the first cuff interval uses the last
right endpoint by the circle period. -/
theorem exists_cuff_gap_angle (x : unitInterval)
    (hx : ∀ i, x ∉ Ioo (a i) (b i)) :
    ∃ i, angle (cuffAngle a b hab x) = angle (cuffAngle a b hab (b i)) := by
  classical
  let L := Finset.univ.filter (fun i => b i ≤ x)
  have hcases (i : ι) : b i ≤ x ∨ x ≤ a i := by
    by_cases h : b i ≤ x
    · exact Or.inl h
    · exact Or.inr (le_of_not_gt fun h' => hx i ⟨h', lt_of_not_ge h⟩)
  by_cases hL : L.Nonempty
  · obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image L b hL
    have hix : b i ≤ x := (Finset.mem_filter.mp hi).2
    refine ⟨i, ?_⟩
    rcases hix.eq_or_lt with he | h
    · rw [he]
    · exact ((cuff_chamber_inner_fibre a b hab h).mpr (Or.inl fun j =>
        (hcases j).elim (fun hj => Or.inl (hmax j
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩))) Or.inr)).symm
  · obtain ⟨i, _, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset ι) b Finset.univ_nonempty
    have hx₀ : cuffAngle a b hab x = 0 := by
      rcases (show (0 : unitInterval) ≤ x from x.property.1).eq_or_lt with he | h
      · rw [← he, cuffAngle_zero]
      · rw [← cuffAngle_zero a b hab]
        exact ((cuffAngle_eq_iff a b hab h).mpr (fun j => Or.inr ((hcases j).resolve_left
          (fun hj => hL ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩)))).symm
    have hi₁ : cuffAngle a b hab (b i) = 1 := by
      rcases (show b i ≤ (1 : unitInterval) from (b i).property.2).eq_or_lt with he | h
      · rw [he, cuffAngle_one]
      · rw [← cuffAngle_one a b hab]
        exact (cuffAngle_eq_iff a b hab h).mpr (fun j => Or.inl (hmax j (Finset.mem_univ j)))
    exact ⟨i, (angle_eq_iff _ _).mpr (Or.inr (Or.inl ⟨hx₀, hi₁⟩))⟩

end Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaCuffGapAngle
