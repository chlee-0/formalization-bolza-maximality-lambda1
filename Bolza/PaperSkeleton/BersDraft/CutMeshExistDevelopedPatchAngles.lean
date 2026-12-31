/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutMeshExistNativeStarAngleSum
public import Bolza.PaperSkeleton.BersDraft.CutMeshExistCornerIsometry
public import Bolza.PaperSkeleton.BersDraft.CutTopologyTriangleProjection
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshExistDevelopedPatchAngles

open Set Metric Topology Model
open ThinPartFanTriangles ThinPartTriangleSquare ThinPartTriangleDirections
open CutTopologyTriangleProjection CutMeshExistCornerIsometry
open CutMeshExistNativeStarRegion CutMeshExistNativeStarAngleSum
open scoped UpperHalfPlane BigOperators

variable {X : Surface}

def patchVertex (T : TrianglePatch X) : Fin 3 → ℍ := ![T.x, T.p, T.q]

theorem patch_angle_eq_corner (T : TrianglePatch X) (i : Fin 3) :
    T.angle i = corner (patchVertex T i) (patchVertex T (i + 1)) (patchVertex T (i + 2)) := by
  fin_cases i <;> rfl

theorem patch_corner_det_ne (T : TrianglePatch X) (i : Fin 3) :
    determinant (patchVertex T i) (patchVertex T (i + 1)) (patchVertex T (i + 2)) ≠ 0 := by
  fin_cases i
  · exact T.nondegenerate
  · change determinant T.p T.q T.x ≠ 0
    rw [determinant_cyclic]
    exact T.nondegenerate
  · change determinant T.q T.x T.p ≠ 0
    rw [determinant_cyclic T.p T.q T.x, determinant_cyclic T.x T.p T.q]
    exact T.nondegenerate

def developedTriangle (T : TrianglePatch X) (i : Fin 3) (g : ℍ ≃ᵢ ℍ) : Set ℍ :=
  triangle (g (patchVertex T i)) (g (patchVertex T (i + 1))) (g (patchVertex T (i + 2)))

/-- The native angle sum on a finite family of corner occurrences after
developing each occurrence by an actual hyperbolic isometry. This applies
to any finite family of cuffs and retains the original patch angles. -/
theorem patch_angle_sum_of_developed_star {ι : Type*} [Fintype ι]
    (patch : ι → TrianglePatch X) (slot : ι → Fin 3) (g : ι → ℍ ≃ᵢ ℍ) (x : ℍ)
    (normal : Option Real.Angle) {r : ℝ} (hr : 0 < r)
    (hcenter : ∀ i, g i (patchVertex (patch i) (slot i)) = x)
    (hdis : Pairwise (fun i j => Disjoint (interior (developedTriangle (patch i) (slot i) (g i)))
      (interior (developedTriangle (patch j) (slot j) (g j)))))
    (hcover : ∀ u ∈ ball x r, (∃ i, u ∈ developedTriangle (patch i) (slot i) (g i)) ↔
      u ∈ starRegion x normal) :
    (∑ i, (patch i).angle (slot i)) = if normal.isSome then Real.pi else 2 * Real.pi := by
  let p (i : ι) := g i (patchVertex (patch i) (slot i + 1))
  let q (i : ι) := g i (patchVertex (patch i) (slot i + 2))
  have hd (i : ι) : determinant x (p i) (q i) ≠ 0 := by
    rw [← hcenter i]
    exact determinant_isometry_ne (g i) (patch_corner_det_ne (patch i) (slot i))
  have ha (i : ι) : corner x (p i) (q i) = (patch i).angle (slot i) := by
    obtain ⟨hp, hq, _⟩ := determinant_vertices _ _ _ (patch_corner_det_ne (patch i) (slot i))
    rw [← hcenter i]
    exact (corner_isometry (g i) hp hq).trans (patch_angle_eq_corner (patch i) (slot i)).symm
  calc
    _ = ∑ i, corner x (p i) (q i) := Finset.sum_congr rfl (fun i _ => (ha i).symm)
    _ = _ := corner_sum_of_native_star x p q normal hr hd
      (by simpa only [developedTriangle, hcenter, p, q] using hdis)
      (by simpa only [developedTriangle, hcenter, p, q] using hcover)

end Bolza.PaperSkeleton.BersDraft.CutMeshExistDevelopedPatchAngles
