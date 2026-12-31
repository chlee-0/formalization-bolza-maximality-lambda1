/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsTriangleCoordinates
public import Bolza.PaperSkeleton.BersDraft.CutMeshTriangleInterior
import Mathlib.Analysis.Convex.Combination
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshExistNativeSimplex

open Set Topology Convexity
open ThinPartFermi (Plane)
open ThinPartNativeHalfspaces ThinPartFanTriangles ThinPartTriangleSquare
open CutMeshCellRealization CutMeshTriangleCoordinates CutMeshTriangleInterior
open scoped UpperHalfPlane BigOperators

private abbrev Reference := CutMeshEqualityPantsTriangleCoordinates.triangle

private theorem coordinateRange_convex : Convex ℝ (range coordinates) := by
  rintro _ ⟨u, rfl⟩ _ ⟨v, rfl⟩ a b ha hb hab
  have hb' : b ≤ 1 := by linarith only [ha, hab]
  refine ⟨interpolate u v b hb hb', ?_⟩
  rw [coordinates_interpolate, show 1 - b = a by linarith only [hab]]

private theorem affine_mem_coordinateRange (x y z : ℍ) (t : Reference) :
    faceAffine x y z t.val ∈ range coordinates := by
  let w : Fin 3 → ℝ := ![1 - t.val.1 - t.val.2, t.val.1, t.val.2]
  let p : Fin 3 → ℍ := ![x, y, z]
  have hw (j : Fin 3) (_ : j ∈ (Finset.univ : Finset (Fin 3))) : 0 ≤ w j := by
    fin_cases j
    · change 0 ≤ 1 - t.val.1 - t.val.2
      linarith only [t.property.2.2]
    · exact t.property.1
    · exact t.property.2.1
  have hsum : ∑ j, w j = 1 := by
    rw [Fin.sum_univ_three]
    change 1 - t.val.1 - t.val.2 + t.val.1 + t.val.2 = 1
    ring
  have h := coordinateRange_convex.sum_mem hw hsum
    (fun j _ => mem_range_self (p j))
  rw [Fin.sum_univ_three] at h
  exact h

private def toReference (x y z : ℍ) (hd : determinant x y z ≠ 0)
    (u : triangle x y z) : Reference :=
  ⟨faceWeights x y z (coordinates u.val), (triangle_eq_preimage_weights x y z hd).le u.property⟩

private theorem toReference_bijective (x y z : ℍ) (hd : determinant x y z ≠ 0) :
    Function.Bijective (toReference x y z hd) := by
  constructor
  · intro u v he
    have h := congrArg (fun t : Reference => faceAffine x y z t.val) he
    apply Subtype.ext
    apply coordinates_injective
    simpa only [toReference, faceAffine_weights x y z hd] using h
  · intro t
    obtain ⟨v, hv⟩ := affine_mem_coordinateRange x y z t
    have htri : v ∈ triangle x y z :=
      ⟨t.val.1, t.val.2, t.property.1, t.property.2.1, t.property.2.2, hv⟩
    refine ⟨⟨v, htri⟩, Subtype.ext ?_⟩
    change faceWeights x y z (coordinates v) = t.val
    rw [hv, faceWeights_affine x y z hd]

private def referenceChart (x y z : ℍ) (hd : determinant x y z ≠ 0) :
    triangle x y z ≃ₜ Reference := by
  letI triangleCompact : CompactSpace (triangle x y z) :=
    isCompact_iff_compactSpace.mp (triangle_compact x y z)
  have h : Continuous (toReference x y z hd) :=
    ((continuous_faceWeights x y z).comp (coordinates_continuous.comp continuous_subtypeVal)).subtype_mk _
  exact (Equiv.ofBijective _ (toReference_bijective x y z hd)).toHomeomorphOfContinuousClosed
    h h.isClosedMap

/-- The barycentric simplex parametrizes any nondegenerate closed native triangle. -/
@[no_expose] def nativeSimplexChart (x y z : ℍ) (hd : determinant x y z ≠ 0) :
    FaceDomain ≃ₜ triangle x y z :=
  CutMeshEqualityPantsTriangleCoordinates.triangleChart.trans (referenceChart x y z hd).symm

theorem nativeSimplexChart_coordinates (x y z : ℍ) (hd : determinant x y z ≠ 0) (t : FaceDomain) :
    coordinates (nativeSimplexChart x y z hd t).val = faceAffine x y z (t.weights 1, t.weights 2) := by
  let G := referenceChart x y z hd
  let F := CutMeshEqualityPantsTriangleCoordinates.triangleChart
  have h : G (nativeSimplexChart x y z hd t) = F t := G.apply_symm_apply (F t)
  have h' := congrArg (fun u : Reference => faceAffine x y z u.val) h
  change faceAffine x y z (faceWeights x y z (coordinates (nativeSimplexChart x y z hd t).val)) =
    faceAffine x y z (F t).val at h'
  simpa only [faceAffine_weights x y z hd, F,
    CutMeshEqualityPantsTriangleCoordinates.triangleChart_val] using h'

theorem nativeSimplexChart_interior (x y z : ℍ) (hd : determinant x y z ≠ 0) (t : FaceDomain) :
    (nativeSimplexChart x y z hd t).val ∈ interior (triangle x y z) ↔ t ∈ positiveWeights := by
  have h := mem_triangle_interior_iff_weights x y z hd (nativeSimplexChart x y z hd t).val
  dsimp only at h
  rw [nativeSimplexChart_coordinates, faceWeights_affine x y z hd] at h
  have hp := CutMeshEqualityPantsTriangleCoordinates.triangleChart_positive t
  rw [CutMeshEqualityPantsTriangleCoordinates.triangleChart_val] at hp
  exact h.trans hp.symm

theorem nativeSimplexChart_corner (x y z : ℍ) (hd : determinant x y z ≠ 0) (i : Fin 3) :
    (nativeSimplexChart x y z hd (StdSimplex.single i)).val = (![x, y, z] : Fin 3 → ℍ) i := by
  apply coordinates_injective
  rw [nativeSimplexChart_coordinates]
  fin_cases i <;> simp [StdSimplex.weights_single, Finsupp.single_apply, faceAffine]

end Bolza.PaperSkeleton.BersDraft.CutMeshExistNativeSimplex
