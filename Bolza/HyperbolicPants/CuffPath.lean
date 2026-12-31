/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.HyperbolicPants.Segments

@[expose] public section
noncomputable section

namespace Bolza.HyperbolicPants.CuffPath
open Set
open HyperbolicPolygons.Hexagon Gluing Segments

def start (H : RightAngledHexagon) (i : Fin 3) : Piece H :=
  ⟨H.vertex (cuffIndex i), vertex_mem_region H _⟩

def finish (H : RightAngledHexagon) (i : Fin 3) : Piece H :=
  ⟨H.vertex (cuffIndex i + 1), vertex_mem_region H _⟩

theorem start_mem_preceding (H : RightAngledHexagon) (i : Fin 3) :
    (start H i).val ∈ H.side (seamIndex (i - 1)) := by
  have he : seamIndex (i - 1) + 1 = cuffIndex i := by
    fin_cases i <;> decide +kernel
  simpa only [start, he] using vertex_mem_side_end H (seamIndex (i - 1))

theorem finish_mem_following (H : RightAngledHexagon) (i : Fin 3) :
    (finish H i).val ∈ H.side (seamIndex i) :=
  vertex_mem_side_start H (seamIndex i)

theorem start_mem_seams (H : RightAngledHexagon) (i : Fin 3) : start H i ∈ seamSet H :=
  mem_iUnion.mpr ⟨i - 1, start_mem_preceding H i⟩

theorem finish_mem_seams (H : RightAngledHexagon) (i : Fin 3) : finish H i ∈ seamSet H :=
  mem_iUnion.mpr ⟨i, finish_mem_following H i⟩

def half (H : RightAngledHexagon) (i : Fin 3) : Path (start H i) (finish H i) where
  toFun := segmentPoint H (start H i) (finish H i)
  continuous_toFun := segmentPoint_continuous H _ _
  source' := segmentPoint_zero H _ _
  target' := segmentPoint_one H _ _

theorem half_mem_side (H : RightAngledHexagon) (i : Fin 3) (t : unitInterval) :
    (half H i t).val ∈ H.side (cuffIndex i) :=
  segmentPoint_mem H _ _ t

theorem half_dist (H : RightAngledHexagon) (i : Fin 3) (t u : unitInterval) :
    dist (half H i t) (half H i u) = H.length (cuffIndex i) * |(t : ℝ) - u| :=
  segmentPoint_dist H _ _ _ _

def leftHalf (H : RightAngledHexagon) (i : Fin 3) :
    Path (left H (start H i)) (left H (finish H i)) :=
  (half H i).map (left_isometry H).continuous

def rightHalf (H : RightAngledHexagon) (i : Fin 3) :
    Path (left H (finish H i)) (left H (start H i)) :=
  ((half H i).symm.map (right_isometry H).continuous).cast
    (seam_identified H _ (finish_mem_seams H i))
    (seam_identified H _ (start_mem_seams H i))

/-- Buser's standard closed cuff (3.1.4), running forward in the first
hexagon and backward in its second copy. -/
def cuff (H : RightAngledHexagon) (i : Fin 3) :
    Path (left H (start H i)) (left H (start H i)) :=
  (leftHalf H i).trans (rightHalf H i)

theorem leftHalf_dist (H : RightAngledHexagon) (i : Fin 3) (t u : unitInterval) :
    dist (leftHalf H i t) (leftHalf H i u) = H.length (cuffIndex i) * |(t : ℝ) - u| := by
  change dist (left H (half H i t)) (left H (half H i u)) = _
  rw [(left_isometry H).dist_eq, half_dist]

theorem rightHalf_dist (H : RightAngledHexagon) (i : Fin 3) (t u : unitInterval) :
    dist (rightHalf H i t) (rightHalf H i u) = H.length (cuffIndex i) * |(t : ℝ) - u| := by
  change dist (right H ((half H i).symm t)) (right H ((half H i).symm u)) = _
  rw [(right_isometry H).dist_eq]
  change dist (half H i (unitInterval.symm t)) (half H i (unitInterval.symm u)) = _
  rw [half_dist, unitInterval.coe_symm_eq, unitInterval.coe_symm_eq]
  congr 1
  rw [abs_sub_comm (1 - (t : ℝ)) (1 - (u : ℝ))]
  congr 1
  ring

def leftParameter (t : unitInterval) (ht : (t : ℝ) ≤ 1 / 2) : unitInterval :=
  ⟨2 * (t : ℝ), ⟨by linarith [t.property.1], by linarith⟩⟩

def rightParameter (t : unitInterval) (ht : 1 / 2 ≤ (t : ℝ)) : unitInterval :=
  ⟨2 * (t : ℝ) - 1, ⟨by linarith, by linarith [t.property.2]⟩⟩

theorem cuff_apply_left (H : RightAngledHexagon) (i : Fin 3) (t : unitInterval)
    (ht : (t : ℝ) ≤ 1 / 2) : cuff H i t = leftHalf H i (leftParameter t ht) := by
  rw [← Path.extend_apply (cuff H i) t.property]
  change ((leftHalf H i).trans (rightHalf H i)).extend (t : ℝ) = _
  rw [Path.extend_trans_of_le_half _ _ ht]
  exact Path.extend_apply (leftHalf H i) (leftParameter t ht).property

theorem cuff_apply_right (H : RightAngledHexagon) (i : Fin 3) (t : unitInterval)
    (ht : 1 / 2 ≤ (t : ℝ)) : cuff H i t = rightHalf H i (rightParameter t ht) := by
  rw [← Path.extend_apply (cuff H i) t.property]
  change ((leftHalf H i).trans (rightHalf H i)).extend (t : ℝ) = _
  rw [Path.extend_trans_of_half_le _ _ ht]
  exact Path.extend_apply (rightHalf H i) (rightParameter t ht).property

end Bolza.HyperbolicPants.CuffPath
