/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsNativeSideSlots
public import Bolza.PaperSkeleton.BersDraft.CutMeshExistRefinedCharacteristic
import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsSimplexSides
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsRefinedSimplexSides

open Set Topology Convexity Model Geodesics
open CutMeshCellRealization CutMeshClosedFan CutMeshPolygonMarks
open CutMeshExistNativeSimplex CutMeshExistRefinedCharacteristic CutMeshExistRefinedFaces
open CutMeshExistSlotParameter CutMeshTriangleBoundary CutMeshTriangleCoordinates
open CutMeshEqualityPantsEdgeInterval CutMeshEqualityPantsSimplexSides
open CutMeshEqualityPantsNativeRefinement CutMeshEqualityPantsNativeRefinementBoundary
open CutMeshEqualityPantsNativeSideSlots CutMeshEqualityPantsNativeSideConverse
open CutMeshEqualityPantsRefinedCWStrata
open CutTopologyCuffAxes CutTopologyCuffCylinder CutTopologyCutCore
open ThinPartFanMeasure ThinPartNativeHalfspaces ThinPartTriangleSquare
open scoped UpperHalfPlane

variable {X : Surface} {c : Fin 3 → SimpleGeodesic X}
variable {A : CuffAxes c} {D : CuffCollars c} {x : ℍ}
variable {P : MarkedPolygonFamily A D x} {k : Fin P.core.count} {n : ℕ}

theorem nativeSidePair_as_corners (T : NativeTriangle) (i : Fin 3) :
    nativeSidePair T i =
      s((![T.x, T.y, T.z] : Fin 3 → ℍ) i, (![T.x, T.y, T.z] : Fin 3 → ℍ) (i + 1)) := by
  fin_cases i <;> rfl

private theorem side_weights (t : EdgeDomain) (i : Fin 3) :
    (StdSimplex.map (sideCorner i) t).weights i = 1 - t.weights 1 ∧
      (StdSimplex.map (sideCorner i) t).weights (i + 1) = t.weights 1 := by
  have h (j : Fin 2) : (StdSimplex.map (sideCorner i) t).weights (sideCorner i j) = t.weights j := by
    simp only [StdSimplex.weights_map, Finsupp.mapDomain_apply_of_injective (sideCorner_injective i)]
  have h₀ : t.weights 0 = 1 - t.weights 1 := by linarith only [t.total_fin_two]
  exact ⟨by simpa [sideCorner, h₀] using h 0, by simpa [sideCorner] using h 1⟩

private theorem faceAffine_on_native_side (T : NativeTriangle) (i : Fin 3) (t : EdgeDomain) :
    let z := StdSimplex.map (sideCorner i) t
    faceAffine T.x T.y T.z (z.weights 1, z.weights 2) =
      (1 - t.weights 1) • coordinates ((![T.x, T.y, T.z] : Fin 3 → ℍ) i) +
        t.weights 1 • coordinates ((![T.x, T.y, T.z] : Fin 3 → ℍ) (i + 1)) := by
  dsimp only
  have hz := side_weight_zero i t
  obtain ⟨h₀, h₁⟩ := side_weights t i
  have hi : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> decide +kernel
  rcases hi with rfl | rfl | rfl
  · change (StdSimplex.map (sideCorner 0) t).weights 1 = t.weights 1 at h₁
    change (StdSimplex.map (sideCorner 0) t).weights 2 = 0 at hz
    rw [h₁, hz]
    change _ = (1 - t.weights 1) • coordinates T.x + t.weights 1 • coordinates T.y
    simp [faceAffine]
  · change (StdSimplex.map (sideCorner 1) t).weights 1 = 1 - t.weights 1 at h₀
    change (StdSimplex.map (sideCorner 1) t).weights 2 = t.weights 1 at h₁
    rw [h₀, h₁]
    change _ = (1 - t.weights 1) • coordinates T.y + t.weights 1 • coordinates T.z
    have hs : 1 - (1 - t.weights 1) - t.weights 1 = 0 := by ring
    simp [faceAffine, hs]
  · change (StdSimplex.map (sideCorner 2) t).weights 2 = 1 - t.weights 1 at h₀
    change (StdSimplex.map (sideCorner 2) t).weights 1 = 0 at hz
    rw [h₀, hz]
    change _ = (1 - t.weights 1) • coordinates T.z + t.weights 1 • coordinates T.x
    have hs : 1 - (1 - t.weights 1) = t.weights 1 := by ring
    simp [faceAffine, hs, add_comm]

theorem cyclicSlot_mem (T : NativeTriangle) (i : Fin 3) :
    s((![T.x, T.y, T.z] : Fin 3 → ℍ) i, (![T.x, T.y, T.z] : Fin 3 → ℍ) (i + 1))
      ∈ triangleEdges T := by
  rw [← nativeSidePair_as_corners T i]
  exact nativeSidePair_mem T i

/-- A refined side retains its two ordered simplex endpoints and
its native closed edge parameter. -/
def refinedSlotMap (S : RefinedFace P k n) (i : Fin 3) : C(EdgeDomain, P.core.piece k) :=
  refinedEdgeMap S (cyclicSlot_mem S.2.val i)

theorem refinedSimplexMap_side (S : RefinedFace P k n) (i : Fin 3) (t : EdgeDomain) :
    refinedSimplexMap S (StdSimplex.map (sideCorner i) t) = refinedSlotMap S i t := by
  have he : refinedSimplexChart S (StdSimplex.map (sideCorner i) t) =
      refinedEdgePoint S (cyclicSlot_mem S.2.val i) t := by
    apply Subtype.ext
    apply coordinates_injective
    let T := S.2.val
    let a := (![T.x, T.y, T.z] : Fin 3 → ℍ) i
    let b := (![T.x, T.y, T.z] : Fin 3 → ℍ) (i + 1)
    change coordinates (nativeSimplexChart T.x T.y T.z (refinedFace_det_ne S)
      (StdSimplex.map (sideCorner i) t)).val =
      coordinates (spokeChart a b (edge_end_ne T (refinedFace_det_ne S) (cyclicSlot_mem T i))
        (edgeInterval t)).val
    rw [nativeSimplexChart_coordinates, spokeChart_coordinates, edgeInterval_val]
    exact faceAffine_on_native_side T i t
  exact congrArg (refinedFaceMap S) he

theorem refinedSlotMap_vertex (S : RefinedFace P k n) (i : Fin 3) (j : Fin 2) :
    refinedSlotMap S i (StdSimplex.single j) =
      refinedSimplexMap S (StdSimplex.single (sideCorner i j)) := by
  rw [← refinedSimplexMap_side, StdSimplex.map_single]

theorem refinedSimplexMap_rim_slots (S : RefinedFace P k n) :
    refinedSimplexMap S '' (positiveWeights : Set FaceDomain)ᶜ =
      ⋃ i : Fin 3, range (refinedSlotMap S i) := by
  ext y
  constructor
  · rintro ⟨t, ht, rfl⟩
    rcases face_positive_or_side t with h | ⟨i, s, rfl⟩
    · exact (ht h).elim
    · exact mem_iUnion.mpr ⟨i, s, (refinedSimplexMap_side S i s).symm⟩
  · intro hy
    obtain ⟨i, s, hs⟩ := mem_iUnion.mp hy
    refine ⟨StdSimplex.map (sideCorner i) s, ?_, (refinedSimplexMap_side S i s).trans hs⟩
    intro hp
    have he := side_weight_zero i s
    have hh := hp (i + 2)
    rw [he] at hh
    exact (lt_irrefl _ hh)

end Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsRefinedSimplexSides
