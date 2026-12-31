/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.HyperbolicPolygons.Hexagon
public import Bolza.HyperbolicPolygons.CuffSides
public import Bolza.HyperbolicPolygons.SeamNormals

@[expose] public section
noncomputable section

namespace Bolza.HyperbolicPolygons.Existence
open Coordinates Lines Hexagon CuffSides SeamNormals Real
open scoped UpperHalfPlane

private def vertices {X Y Z : GeodesicLine}
    (hZX : SeamPair Z X) (hXY : SeamPair X Y) (hYZ : SeamPair Y Z) : Fin 6 → ℍ :=
  ![hZX.start, hZX.symm.start, hXY.start, hXY.symm.start, hYZ.start, hYZ.symm.start]

private def sides {X Y Z : GeodesicLine}
    (hZX : SeamPair Z X) (hXY : SeamPair X Y) (hYZ : SeamPair Y Z) : Fin 6 → GeodesicLine :=
  ![cuffLine hZX Y, X, cuffLine hXY Z, Y, cuffLine hYZ X, Z]

private theorem start_mem {X Y Z : GeodesicLine}
    (hZX : SeamPair Z X) (hXY : SeamPair X Y) (hYZ : SeamPair Y Z) (i : Fin 6) :
    vertices hZX hXY hYZ i ∈ (sides hZX hXY hYZ i).carrier := by
  fin_cases i
  · exact (cuffLine_mem hZX Y).1
  · exact hZX.symm.start_mem
  · exact (cuffLine_mem hXY Z).1
  · exact hXY.symm.start_mem
  · exact (cuffLine_mem hYZ X).1
  · exact hYZ.symm.start_mem

private theorem end_mem {X Y Z : GeodesicLine}
    (hZX : SeamPair Z X) (hXY : SeamPair X Y) (hYZ : SeamPair Y Z) (i : Fin 6) :
    vertices hZX hXY hYZ (i + 1) ∈ (sides hZX hXY hYZ i).carrier := by
  fin_cases i
  · exact (cuffLine_mem hZX Y).2
  · exact hXY.start_mem
  · exact (cuffLine_mem hXY Z).2
  · exact hYZ.start_mem
  · exact (cuffLine_mem hYZ X).2
  · exact hZX.start_mem

private theorem right_angle {X Y Z : GeodesicLine}
    (hZX : SeamPair Z X) (hXY : SeamPair X Y) (hYZ : SeamPair Y Z) (i : Fin 6) :
    (sides hZX hXY hYZ i).Perpendicular (sides hZX hXY hYZ (i + 1)) := by
  fin_cases i
  · exact (cuffLine_perp hZX Y).2
  · exact (form_comm _ _).trans (cuffLine_perp hXY Z).1
  · exact (cuffLine_perp hXY Z).2
  · exact (form_comm _ _).trans (cuffLine_perp hYZ X).1
  · exact (cuffLine_perp hYZ X).2
  · exact (form_comm _ _).trans (cuffLine_perp hZX Y).1

private theorem seam_foot_inside {L M K : GeodesicLine}
    (h : SeamPair L M) (hLK : SeamPair L K) (hMK : SeamPair M K) :
    form (coord h.start) K.outward < 0 :=
  h.start_inner _ (hLK.separated.le.trans (by norm_num))
    (hMK.separated.le.trans (by norm_num)) (Or.inl (hLK.separated.trans (by norm_num)))

private theorem strict_side {X Y Z : GeodesicLine}
    (hZX : SeamPair Z X) (hXY : SeamPair X Y) (hYZ : SeamPair Y Z)
    (i j : Fin 6) (hj : j ≠ i) (hj' : j ≠ i + 1) :
    form (coord (vertices hZX hXY hYZ j)) (sides hZX hXY hYZ i).outward < 0 := by
  fin_cases i
  · obtain ⟨h₁,h₂,h₃,h₄⟩ := cuffLine_other_feet hZX hYZ.symm hXY
    fin_cases j
    · exact (hj rfl).elim
    · exact (hj' rfl).elim
    · exact h₃
    · exact h₄
    · exact h₂
    · exact h₁
  · fin_cases j
    · exact hZX.start_opposite
    · exact (hj rfl).elim
    · exact (hj' rfl).elim
    · exact hXY.symm.start_opposite
    · exact seam_foot_inside hYZ hXY.symm hZX
    · exact seam_foot_inside hYZ.symm hZX hXY.symm
  · obtain ⟨h₁,h₂,h₃,h₄⟩ := cuffLine_other_feet hXY hZX.symm hYZ
    fin_cases j
    · exact h₂
    · exact h₁
    · exact (hj rfl).elim
    · exact (hj' rfl).elim
    · exact h₃
    · exact h₄
  · fin_cases j
    · exact seam_foot_inside hZX hYZ.symm hXY
    · exact seam_foot_inside hZX.symm hXY hYZ.symm
    · exact hXY.start_opposite
    · exact (hj rfl).elim
    · exact (hj' rfl).elim
    · exact hYZ.symm.start_opposite
  · obtain ⟨h₁,h₂,h₃,h₄⟩ := cuffLine_other_feet hYZ hXY.symm hZX
    fin_cases j
    · exact h₃
    · exact h₄
    · exact h₂
    · exact h₁
    · exact (hj rfl).elim
    · exact (hj' rfl).elim
  · fin_cases j
    · exact (hj' rfl).elim
    · exact hZX.symm.start_opposite
    · exact seam_foot_inside hXY hZX.symm hYZ
    · exact seam_foot_inside hXY.symm hYZ hZX.symm
    · exact hYZ.start_opposite
    · exact (hj rfl).elim

/-- Buser 2.4.2, using the three seam lines from his §1.7 construction. -/
theorem exists_rightAngledHexagon (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    ∃ H : RightAngledHexagon, H.length 0 = a ∧ H.length 2 = b ∧ H.length 4 = c := by
  obtain ⟨X,Y,Z,hZX,hXY,hYZ,hX,hY,hZ⟩ := exists_seamNormals a b c ha hb
  have h(a : ℝ) (ha : 0 < a) : -cosh a < -1 :=
    neg_lt_neg (one_lt_cosh.mpr (ne_of_gt ha))
  let p : SeamPair Z X := ⟨by rw [hZX]; exact h a ha, hZ.le, hX.ge, by linarith⟩
  let q : SeamPair X Y := ⟨by rw [hXY]; exact h b hb, hX.ge, hY.le, by linarith⟩
  let r : SeamPair Y Z := ⟨by rw [hYZ]; exact h c hc, hY.le, hZ.le, by linarith⟩
  let H : RightAngledHexagon :=
    ⟨vertices p q r, sides p q r, start_mem p q r, end_mem p q r, right_angle p q r, strict_side p q r⟩
  refine ⟨H, ?_, ?_, ?_⟩
  · change dist p.start p.symm.start = a
    apply cosh_strictMonoOn.injOn dist_nonneg ha.le
    rw [p.start_dist, hZX, neg_neg]
  · change dist q.start q.symm.start = b
    apply cosh_strictMonoOn.injOn dist_nonneg hb.le
    rw [q.start_dist, hXY, neg_neg]
  · change dist r.start r.symm.start = c
    apply cosh_strictMonoOn.injOn dist_nonneg hc.le
    rw [r.start_dist, hYZ, neg_neg]

end Bolza.HyperbolicPolygons.Existence
