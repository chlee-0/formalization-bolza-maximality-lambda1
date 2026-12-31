/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutMeshExistSlotHalves
public import Bolza.PaperSkeleton.BersDraft.CutMeshTriangleBoundary
import Bolza.ThinPartCellRadial
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshExistSlotHeight

open Set Filter Topology
open CutMeshExistSlotHalves CutMeshTriangleBoundary
open ThinPartFermi (Plane)
open ThinPartNativeHalfspaces ThinPartCellRadial
open scoped UpperHalfPlane

/-- Signed twice-area with the oriented edge as the first two vertices. -/
def edgeHeight (z p : ℍ) (y : Plane) : ℝ :=
  ((coordinates p).1 - (coordinates z).1) * (y.2 - (coordinates z).2) -
    ((coordinates p).2 - (coordinates z).2) * (y.1 - (coordinates z).1)

private theorem height_zero_on_openSpoke {z p w : ℍ} (hw : w ∈ openSpoke z p) :
    edgeHeight z p (coordinates w) = 0 := by
  change coordinates w ∈ openSegment ℝ (coordinates z) (coordinates p) at hw
  rw [openSegment_eq_image] at hw
  obtain ⟨t, _, ht⟩ := hw
  change (1 - t) • coordinates z + t • coordinates p = coordinates w at ht
  rw [← ht]
  simp only [edgeHeight, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

private def normal (z p : ℍ) : Plane :=
  (-((coordinates p).2 - (coordinates z).2), (coordinates p).1 - (coordinates z).1)

private theorem normal_square_pos {z p : ℍ} (hne : z ≠ p) :
    (normal z p).1 ^ 2 + (normal z p).2 ^ 2 > 0 := by
  by_cases h : (coordinates p).1 = (coordinates z).1
  · have hh : (coordinates p).2 ≠ (coordinates z).2 :=
      fun he => hne (coordinates_injective (Prod.ext h he)).symm
    exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (neg_ne_zero.mpr (sub_ne_zero.mpr hh)))
      (sq_nonneg _)
  · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero (sub_ne_zero.mpr h))

private theorem normal_line_height (z p : ℍ) (y : Plane) (t : ℝ) :
    edgeHeight z p (y + t • normal z p) =
      edgeHeight z p y + t * ((normal z p).1 ^ 2 + (normal z p).2 ^ 2) := by
  simp only [edgeHeight, normal, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

private theorem plane_mem_closure_strictHalf {z p : ℍ} (hne : z ≠ p) {y : Plane}
    (hy : edgeHeight z p y = 0) (b : Bool) : y ∈ closure (strictHalf (edgeHeight z p) b) := by
  let L : ℝ → Plane := fun t => y + t • normal z p
  have hc : Continuous L := continuous_const.add (continuous_id.smul continuous_const)
  have hL : L 0 = y := by simp [L]
  have hp := normal_square_pos hne
  cases b
  · have hmem : L 0 ∈ closure (L '' Iio (0 : ℝ)) :=
      image_closure_subset_closure_image hc
        (mem_image_of_mem L (show (0 : ℝ) ∈ closure (Iio (0 : ℝ)) by simp [closure_Iio]))
    rw [hL] at hmem
    refine closure_mono ?_ hmem
    rintro _ ⟨t, ht, rfl⟩
    change edgeHeight z p (y + t • normal z p) < 0
    rw [normal_line_height, hy, zero_add]
    exact mul_neg_of_neg_of_pos ht hp
  · have hmem : L 0 ∈ closure (L '' Ioi (0 : ℝ)) :=
      image_closure_subset_closure_image hc
        (mem_image_of_mem L (show (0 : ℝ) ∈ closure (Ioi (0 : ℝ)) by simp [closure_Ioi]))
    rw [hL] at hmem
    refine closure_mono ?_ hmem
    rintro _ ⟨t, ht, rfl⟩
    change 0 < edgeHeight z p (y + t • normal z p)
    rw [normal_line_height, hy, zero_add]
    exact mul_pos ht hp

theorem openSpoke_mem_closure_strictHalf {z p w : ℍ} (hne : z ≠ p)
    (hw : w ∈ openSpoke z p) (b : Bool) :
    w ∈ closure (strictHalf (edgeHeight z p ∘ coordinates) b) := by
  change w ∈ closure (coordinates ⁻¹' strictHalf (edgeHeight z p) b)
  rw [← coordinates_openMap.preimage_closure_eq_closure_preimage coordinates_continuous]
  exact plane_mem_closure_strictHalf hne (height_zero_on_openSpoke hw) b

end Bolza.PaperSkeleton.BersDraft.CutMeshExistSlotHeight
