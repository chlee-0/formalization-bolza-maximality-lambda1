/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutMeshTriangleCoordinates
import Bolza.ThinPartCellRadial
import Bolza.ThinPartTriangleAngles
import Bolza.ThinPartJunctionCorners
import Mathlib.Tactic.Ring

@[expose] public section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshTriangleInterior

open Set Topology
open CutMeshTriangleCoordinates
open ThinPartFermi (Plane)
open ThinPartNativeHalfspaces ThinPartCellRadial ThinPartFanTriangles ThinPartFanMeasure
open ThinPartTriangleSquare ThinPartTriangleAngles ThinPartJunctionCorners
open ThinPartTriangleDirections (determinant_cyclic)
open scoped UpperHalfPlane

def weightRegion : Set Plane :=
  Prod.fst ⁻¹' Ici (0 : ℝ) ∩
    (Prod.snd ⁻¹' Ici (0 : ℝ) ∩ (fun t : Plane => t.1 + t.2) ⁻¹' Iic (1 : ℝ))

private def sumShear : Plane ≃ₜ Plane where
  toFun t := (t.1 + t.2, t.2)
  invFun t := (t.1 - t.2, t.2)
  left_inv t := Prod.ext (add_sub_cancel_right t.1 t.2) rfl
  right_inv t := Prod.ext (sub_add_cancel t.1 t.2) rfl
  continuous_toFun := (continuous_fst.add continuous_snd).prodMk continuous_snd
  continuous_invFun := (continuous_fst.sub continuous_snd).prodMk continuous_snd

theorem mem_interior_weightRegion (t : Plane) :
    t ∈ interior weightRegion ↔ 0 < t.1 ∧ 0 < t.2 ∧ t.1 + t.2 < 1 := by
  have hopen : IsOpenMap (fun t : Plane => t.1 + t.2) :=
    isOpenMap_fst.comp sumShear.isOpenMap
  rw [weightRegion, interior_inter, interior_inter,
    ← isOpenMap_fst.preimage_interior_eq_interior_preimage continuous_fst,
    ← isOpenMap_snd.preimage_interior_eq_interior_preimage continuous_snd,
    ← hopen.preimage_interior_eq_interior_preimage (continuous_fst.add continuous_snd)]
  simp only [interior_Ici, interior_Iic, mem_inter_iff, mem_preimage, mem_Ioi, mem_Iio]

theorem triangle_eq_preimage_weights (z p q : ℍ) (hd : determinant z p q ≠ 0) :
    triangle z p q = (faceWeights z p q ∘ coordinates) ⁻¹' weightRegion := by
  ext y
  constructor
  · rintro ⟨u, v, hu, hv, huv, he⟩
    change faceWeights z p q (coordinates y) ∈ weightRegion
    have he' : coordinates y = faceAffine z p q (u, v) := he
    rw [he', faceWeights_affine z p q hd]
    exact ⟨hu, hv, huv⟩
  · intro hy
    let t := faceWeights z p q (coordinates y)
    have h : 0 ≤ t.1 ∧ 0 ≤ t.2 ∧ t.1 + t.2 ≤ 1 := hy
    exact ⟨t.1, t.2, h.1, h.2.1, h.2.2, (faceAffine_weights z p q hd (coordinates y)).symm⟩

/-- A native triangle point is inside the face exactly when all three
barycentric weights are positive. -/
theorem mem_triangle_interior_iff_weights (z p q : ℍ) (hd : determinant z p q ≠ 0) (y : ℍ) :
    let t := faceWeights z p q (coordinates y)
    y ∈ interior (triangle z p q) ↔ 0 < t.1 ∧ 0 < t.2 ∧ t.1 + t.2 < 1 := by
  dsimp only
  have hopen : IsOpenMap (faceWeights z p q ∘ coordinates) :=
    (faceCoordinateHomeomorph z p q hd).symm.isOpenMap.comp coordinates_openMap
  have hcont : Continuous (faceWeights z p q ∘ coordinates) :=
    (continuous_faceWeights z p q).comp coordinates_continuous
  rw [triangle_eq_preimage_weights z p q hd, ← hopen.preimage_interior_eq_interior_preimage hcont]
  exact mem_interior_weightRegion _

theorem spoke_left_not_mem_triangleInterior {z p q y : ℍ} (hd : determinant z p q ≠ 0)
    (hy : y ∈ spoke z p) : y ∉ interior (triangle z p q) := by
  intro hy'
  obtain ⟨t, _, _, ht⟩ := hy
  have he : coordinates y = faceAffine z p q (t, 0) := by
    simpa only [faceAffine, sub_zero, zero_smul, add_zero] using ht
  have hh := (mem_triangle_interior_iff_weights z p q hd y).mp hy'
  rw [he, faceWeights_affine z p q hd] at hh
  exact (lt_irrefl (0 : ℝ)) hh.2.1

theorem spoke_right_not_mem_triangleInterior {z p q y : ℍ} (hd : determinant z p q ≠ 0)
    (hy : y ∈ spoke z q) : y ∉ interior (triangle z p q) := by
  rw [triangle_swap z p q]
  apply spoke_left_not_mem_triangleInterior _ hy
  rw [determinant_swap]
  exact neg_ne_zero.mpr hd

theorem spoke_base_not_mem_triangleInterior {z p q y : ℍ} (hd : determinant z p q ≠ 0)
    (hy : y ∈ spoke p q) : y ∉ interior (triangle z p q) := by
  rw [triangle_cyclic z p q]
  apply spoke_left_not_mem_triangleInterior _ hy
  rw [determinant_cyclic]
  exact hd

end Bolza.PaperSkeleton.BersDraft.CutMeshTriangleInterior
