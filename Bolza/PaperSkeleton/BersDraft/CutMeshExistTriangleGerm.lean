/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutMeshExistSlotHeight
public import Bolza.PaperSkeleton.BersDraft.CutMeshTriangleInterior
import Bolza.ThinPartTriangleSquare

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshExistTriangleGerm

open Set Filter Topology
open CutMeshExistSlotHalves CutMeshExistSlotHeight
open CutMeshTriangleBoundary CutMeshTriangleCoordinates CutMeshTriangleInterior
open ThinPartNativeHalfspaces ThinPartFanTriangles ThinPartTriangleSquare
open scoped UpperHalfPlane

def triangleSide (z p q : ℍ) : Bool := decide (0 < determinant z p q)

private theorem height_div_sign {d h : ℝ} (hd : d ≠ 0) :
    ((0 ≤ h / d) ↔ if decide (0 < d) then 0 ≤ h else h ≤ 0) ∧
    ((0 < h / d) ↔ if decide (0 < d) then 0 < h else h < 0) := by
  rcases lt_or_gt_of_ne hd with hn | hp
  · simp [div_nonneg_iff, div_pos_iff, hn, hn.le, not_le.mpr hn, not_lt_of_ge hn.le]
  · simp [div_nonneg_iff, div_pos_iff, hp, hp.le, not_le.mpr hp, not_lt_of_ge hp.le]

private theorem positive_edge_weights_near {z p q w : ℍ}
    (hd : determinant z p q ≠ 0) (hw : w ∈ openSpoke z p) :
    ∀ᶠ y in 𝓝 w, 0 < (faceWeights z p q (coordinates y)).1 ∧
      (faceWeights z p q (coordinates y)).1 + (faceWeights z p q (coordinates y)).2 < 1 := by
  change coordinates w ∈ openSegment ℝ (coordinates z) (coordinates p) at hw
  rw [openSegment_eq_image] at hw
  obtain ⟨t, ht, he⟩ := hw
  have hA : coordinates w = faceAffine z p q (t, 0) := by
    simpa only [faceAffine, sub_zero, zero_smul, add_zero] using he.symm
  have hwgt : faceWeights z p q (coordinates w) = (t, 0) :=
    (congrArg (faceWeights z p q) hA).trans (faceWeights_affine z p q hd (t, 0))
  have hc := (continuous_faceWeights z p q).comp coordinates_continuous
  have h₁ : 0 < (faceWeights z p q (coordinates w)).1 := by
    rw [hwgt]
    exact ht.1
  have h₂ : (faceWeights z p q (coordinates w)).1 + (faceWeights z p q (coordinates w)).2 < 1 := by
    rw [hwgt, add_zero]
    exact ht.2
  exact (hc.fst.continuousAt.eventually (Ioi_mem_nhds h₁)).and
    ((hc.fst.add hc.snd).continuousAt.eventually (Iio_mem_nhds h₂))

/-- At a relative interior point of an edge, the two endpoint weights
stay positive. The remaining weight decides membership in the face. -/
theorem triangle_germ_at_openSpoke {z p q w : ℍ}
    (hd : determinant z p q ≠ 0) (hw : w ∈ openSpoke z p) :
    ∀ᶠ y in 𝓝 w,
      (y ∈ triangle z p q ↔ y ∈ closedHalf (edgeHeight z p ∘ coordinates) (triangleSide z p q)) ∧
      (y ∈ interior (triangle z p q) ↔
        y ∈ strictHalf (edgeHeight z p ∘ coordinates) (triangleSide z p q)) := by
  filter_upwards [positive_edge_weights_near hd hw] with y hy
  let t := faceWeights z p q (coordinates y)
  have hclosed : y ∈ triangle z p q ↔ 0 ≤ t.2 := by
    rw [triangle_eq_preimage_weights z p q hd]
    change (0 ≤ t.1 ∧ 0 ≤ t.2 ∧ t.1 + t.2 ≤ 1) ↔ 0 ≤ t.2
    exact ⟨fun h => h.2.1, fun h => ⟨hy.1.le, h, hy.2.le⟩⟩
  have hopen : y ∈ interior (triangle z p q) ↔ 0 < t.2 := by
    have hweights : y ∈ interior (triangle z p q) ↔
        0 < t.1 ∧ 0 < t.2 ∧ t.1 + t.2 < 1 :=
      mem_triangle_interior_iff_weights z p q hd y
    exact hweights.trans ⟨fun h => h.2.1, fun h => ⟨hy.1, h, hy.2⟩⟩
  exact ⟨hclosed.trans (height_div_sign (h := edgeHeight z p (coordinates y)) hd).1,
    hopen.trans (height_div_sign (h := edgeHeight z p (coordinates y)) hd).2⟩

end Bolza.PaperSkeleton.BersDraft.CutMeshExistTriangleGerm
