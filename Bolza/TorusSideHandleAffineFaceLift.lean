/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutMeshCellRealization
public import Bolza.PaperSkeleton.BersDraft.CutMeshTriangleCoordinates
import Bolza.ThinPartCellRadial
import Bolza.PaperSkeleton.BersDraft.CutMeshTriangleInterior
import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsTriangleCoordinates
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.TorusSideHandleAffineFaceLift

open Set Topology Convexity
open PaperSkeleton.BersDraft.CutMeshCellRealization
open PaperSkeleton.BersDraft.CutMeshTriangleCoordinates
open PaperSkeleton.BersDraft.CutMeshTriangleInterior (mem_triangle_interior_iff_weights)
open PaperSkeleton.BersDraft.CutMeshEqualityPantsTriangleCoordinates (triangleChart_positive triangleChart_val)
open ThinPartFermi (Plane)
open ThinPartNativeHalfspaces ThinPartCellRadial
open ThinPartTriangleSquare (determinant)
open ThinPartFanTriangles (triangle)
open scoped UpperHalfPlane BigOperators

private theorem coordinates_range_convex : Convex ℝ (range coordinates) := by
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ a b ha hb hab
  have hb' : b ≤ 1 := by linarith only [ha, hab]
  refine ⟨interpolate x y b hb hb', ?_⟩
  rw [coordinates_interpolate, show 1 - b = a by linarith only [hab]]

private theorem faceAffine_domain (x y z : ℍ) (t : FaceDomain) :
    (faceAffine x y z (t.weights 1, t.weights 2)).1 ^ 2 <
      (faceAffine x y z (t.weights 1, t.weights 2)).2 := by
  let V : Fin 3 → ℍ := ![x, y, z]
  have hsum : (∑ i : Fin 3, t.weights i) = 1 := t.total_of_fintype
  have hmem : (∑ i : Fin 3, t.weights i • coordinates (V i)) ∈ range coordinates :=
    coordinates_range_convex.sum_mem (t := Finset.univ) (fun i _ => t.weights_nonneg i) hsum
      (fun i _ => mem_range_self (V i))
  have h₀ : t.weights 0 = 1 - t.weights 1 - t.weights 2 := by
    rw [Fin.sum_univ_three] at hsum
    linarith only [hsum]
  rw [Fin.sum_univ_three] at hmem
  change t.weights 0 • coordinates x + t.weights 1 • coordinates y + t.weights 2 • coordinates z ∈
    range coordinates at hmem
  rw [h₀] at hmem
  obtain ⟨u, hu⟩ : faceAffine x y z (t.weights 1, t.weights 2) ∈ range coordinates := hmem
  rw [← hu]
  exact coordinates_domain u

/-- The standard barycentric parametrization upstairs, with the
three vertices in the order of the actual simplex parameters. -/
@[no_expose] def affineFaceLift (x y z : ℍ) : C(FaceDomain, ℍ) := by
  let F (t : FaceDomain) : {p : Plane | p.1 ^ 2 < p.2} :=
    ⟨faceAffine x y z (t.weights 1, t.weights 2), faceAffine_domain x y z t⟩
  have hF : Continuous F := ((continuous_faceAffine x y z).comp
    ((StdSimplex.continuous_weights_apply (R := ℝ) (1 : Fin 3)).prodMk
      (StdSimplex.continuous_weights_apply (R := ℝ) (2 : Fin 3)))).subtype_mk (faceAffine_domain x y z)
  exact ⟨fun t => coordinateHomeomorph.symm (F t), coordinateHomeomorph.symm.continuous.comp hF⟩

theorem affineFaceLift_coordinates (x y z : ℍ) (t : FaceDomain) :
    coordinates (affineFaceLift x y z t) = faceAffine x y z (t.weights 1, t.weights 2) := by
  change coordinates (fromCoordinates _ (faceAffine_domain x y z t)) = _
  exact coordinates_from _ _

theorem affineFaceLift_single (x y z : ℍ) (i : Fin 3) :
    affineFaceLift x y z (StdSimplex.single i) = (![x, y, z] : Fin 3 → ℍ) i := by
  apply coordinates_injective
  rw [affineFaceLift_coordinates]
  fin_cases i <;> simp [StdSimplex.weights_single, Finsupp.single_apply, faceAffine]

theorem affineFaceLift_mem_interior {x y z : ℍ} (h : determinant x y z ≠ 0) (t : FaceDomain) :
    affineFaceLift x y z t ∈ interior (triangle x y z) ↔ t ∈ positiveWeights := by
  have he := mem_triangle_interior_iff_weights x y z h (affineFaceLift x y z t)
  dsimp only at he
  rw [affineFaceLift_coordinates, faceWeights_affine _ _ _ h] at he
  have ht := triangleChart_positive t
  rw [triangleChart_val] at ht
  exact he.trans ht.symm

end Bolza.TorusSideHandleAffineFaceLift
