/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutMeshExistTriangleGerm
public import Bolza.PaperSkeleton.Model
import Bolza.ThinPartSideOrientation
import Bolza.ThinPartTriangleAngles
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.TorusSideHandleTriangleSigns

open Set Filter Topology PaperSkeleton.Model
open PaperSkeleton.BersDraft.CutMeshExistSlotHeight
open PaperSkeleton.BersDraft.CutMeshExistTriangleGerm
open PaperSkeleton.BersDraft.CutMeshTriangleBoundary
open ThinPartFanTriangles ThinPartNativeHalfspaces ThinPartTriangleSquare
open ThinPartTriangleDirections (determinant_cyclic determinant_vertices)
open ThinPartTriangleAngles (determinant_swap)
open scoped UpperHalfPlane

/-- The orientation of the ordered vertices in the native affine coordinates. -/
def triangleSign (x y z : ℍ) : ℤ := if 0 < determinant x y z then 1 else -1

theorem triangleSign_sq (x y z : ℍ) : triangleSign x y z ^ 2 = 1 := by
  unfold triangleSign
  split <;> norm_num

/-- Reversing the edge reverses the affine determinant. -/
theorem determinant_swap_edge (x y z : ℍ) : determinant y x z = -determinant x y z :=
  (determinant_cyclic z y x).trans (by
    rw [determinant_swap z x y, determinant_cyclic y z x, determinant_cyclic x y z])

theorem triangleSign_swap_edge {x y z : ℍ} (h : determinant x y z ≠ 0) :
    triangleSign y x z = -triangleSign x y z := by
  simp only [triangleSign, determinant_swap_edge x y z]
  rcases lt_or_gt_of_ne h with hn | hp
  · norm_num [neg_pos.mpr hn, not_lt_of_ge hn.le]
  · simp only [if_neg (not_lt_of_ge (neg_nonpos.mpr hp.le)), if_pos hp]

theorem determinant_deck_ne (X : Surface) (g : X.group) {x y z : ℍ} (h : determinant x y z ≠ 0) :
    determinant ((g : ℍ ≃ᵢ ℍ) x) ((g : ℍ ≃ᵢ ℍ) y) ((g : ℍ ≃ᵢ ℍ) z) ≠ 0 := by
  obtain ⟨a, ha⟩ := X.orientation g
  rw [← ha, ThinPartSideOrientation.native_determinant]
  exact div_ne_zero h (mul_ne_zero
    (mul_ne_zero (ThinPartSideOrientation.matrixWeight_pos a x).ne'
      (ThinPartSideOrientation.matrixWeight_pos a y).ne') (ThinPartSideOrientation.matrixWeight_pos a z).ne')

/-- The surface deck group preserves the sign of the actual ordered triangle. -/
theorem triangleSign_deck (X : Surface) (g : X.group) (x y z : ℍ) :
    triangleSign ((g : ℍ ≃ᵢ ℍ) x) ((g : ℍ ≃ᵢ ℍ) y) ((g : ℍ ≃ᵢ ℍ) z) = triangleSign x y z := by
  obtain ⟨a, ha⟩ := X.orientation g
  rw [← ha]
  simp only [triangleSign, ThinPartSideOrientation.native_determinant_pos]

private theorem signs_differ_of_disjoint_interiors {x y u v w : ℍ}
    (hu : determinant x y u ≠ 0) (hv : determinant x y v ≠ 0) (hw : w ∈ openSpoke x y)
    (hdis : Disjoint (interior (triangle x y u)) (interior (triangle x y v))) :
    triangleSide x y u ≠ triangleSide x y v := by
  intro he
  have hnear := openSpoke_mem_closure_strictHalf (determinant_vertices x y u hu).1 hw (triangleSide x y u)
  obtain ⟨z, ⟨huz, hvz⟩, hz⟩ := (mem_closure_iff_nhds.mp hnear) _
    ((triangle_germ_at_openSpoke hu hw).and (triangle_germ_at_openSpoke hv hw))
  exact Set.disjoint_left.mp hdis (huz.2.mpr hz) (hvz.2.mpr (he ▸ hz))

/-- Two nondegenerate triangles with the same directed edge and disjoint
interiors have opposite signs. The strict half-plane germs meet near
an open edge point if the signs agree. -/
theorem triangleSigns_cancel_of_disjoint {x y u v w : ℍ}
    (hu : determinant x y u ≠ 0) (hv : determinant x y v ≠ 0) (hw : w ∈ openSpoke x y)
    (hdis : Disjoint (interior (triangle x y u)) (interior (triangle x y v))) :
    triangleSign x y u + triangleSign x y v = 0 := by
  have hne := signs_differ_of_disjoint_interiors hu hv hw hdis
  by_cases hp : 0 < determinant x y u <;> by_cases hq : 0 < determinant x y v
  · exact (hne (by simp [triangleSide, hp, hq])).elim
  · norm_num [triangleSign, hp, hq]
  · norm_num [triangleSign, hp, hq]
  · exact (hne (by simp [triangleSide, hp, hq])).elim

end Bolza.TorusSideHandleTriangleSigns
