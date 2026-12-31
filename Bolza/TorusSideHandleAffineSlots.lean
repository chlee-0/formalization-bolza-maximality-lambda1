/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.TorusSideHandleAffineCompression
public import Bolza.PaperSkeleton.BersDraft.CutMeshTriangleBoundary
import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsSimplexSides
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.TorusSideHandleAffineSlots

open Set Topology Convexity PaperSkeleton.Model
open PaperSkeleton.BersDraft.CutMeshCellRealization
open PaperSkeleton.BersDraft.CutMeshTriangleBoundary
open PaperSkeleton.BersDraft.CutMeshEqualityPantsSimplexSides
open PaperSkeleton.BersDraft.CutTopologyTriangleProjection
open PaperSkeleton.BersDraft.CutMeshTriangleCoordinates
open ThinPartNativeHalfspaces
open TorusSideHandleAffineCompression TorusSideHandleAffineFaceLift TorusSideHandleClosedCorners
open scoped UpperHalfPlane

variable {X : Surface}

def nativeSlot (P : TrianglePatch X) (i : Fin 3) : C(EdgeDomain, ℍ) :=
  (patchParam P).comp ⟨StdSimplex.map (sideCorner i), StdSimplex.continuous_map (R := ℝ) (sideCorner i)⟩

theorem nativeSlot_single (P : TrianglePatch X) (i : Fin 3) (j : Fin 2) :
    nativeSlot P i (StdSimplex.single j) = patchCorner P (sideCorner i j) := by
  change patchParam P (StdSimplex.map (sideCorner i) (StdSimplex.single j)) = _
  rw [StdSimplex.map_single, patchParam_single]

private theorem slot_coordinates (P : TrianglePatch X) (i : Fin 3) (t : EdgeDomain) :
    coordinates (nativeSlot P i t) =
      (1 - t.weights 1) • coordinates (patchCorner P i) +
        t.weights 1 • coordinates (patchCorner P (i + 1)) := by
  let u := StdSimplex.map (sideCorner i) t
  have hw (j : Fin 2) : u.weights (sideCorner i j) = t.weights j := by
    change (StdSimplex.map (sideCorner i) t).weights (sideCorner i j) = _
    rw [StdSimplex.weights_map, Finsupp.mapDomain_apply_of_injective (sideCorner_injective i)]
  have hz : u.weights (i + 2) = 0 := side_weight_zero i t
  have hsum : t.weights 0 + t.weights 1 = 1 := t.total_fin_two
  have h0 : t.weights 0 = 1 - t.weights 1 := by linarith only [hsum]
  change coordinates (affineFaceLift P.x P.p P.q u) = _
  rw [affineFaceLift_coordinates]
  have hw0 := hw 0
  have hw1 := hw 1
  clear hw
  fin_cases i
  · change u.weights 1 = t.weights 1 at hw1
    change u.weights 2 = 0 at hz
    change faceAffine P.x P.p P.q (u.weights 1, u.weights 2) =
      (1 - t.weights 1) • coordinates P.x + t.weights 1 • coordinates P.p
    rw [hw1, hz]
    simp only [faceAffine, sub_zero, zero_smul, add_zero]
  · change u.weights 1 = t.weights 0 at hw0
    change u.weights 2 = t.weights 1 at hw1
    change faceAffine P.x P.p P.q (u.weights 1, u.weights 2) =
      (1 - t.weights 1) • coordinates P.p + t.weights 1 • coordinates P.q
    have hp : 1 - t.weights 0 - t.weights 1 = 0 := by linarith only [hsum]
    rw [hw0, hw1]
    simp only [faceAffine, hp, zero_smul, zero_add]
    rw [h0]
  · change u.weights 1 = 0 at hz
    change u.weights 2 = t.weights 0 at hw0
    change faceAffine P.x P.p P.q (u.weights 1, u.weights 2) =
      (1 - t.weights 1) • coordinates P.q + t.weights 1 • coordinates P.x
    have hp : 1 - t.weights 0 = t.weights 1 := by linarith only [hsum]
    rw [hz, hw0]
    simp only [faceAffine, sub_zero, zero_smul, add_zero]
    rw [hp, h0, add_comm]

theorem nativeSlot_openSpoke (P : TrianglePatch X) (i : Fin 3) {t : EdgeDomain}
    (ht : t ∈ positiveWeights) :
    nativeSlot P i t ∈ openSpoke (nativeSlot P i (StdSimplex.single 0))
      (nativeSlot P i (StdSimplex.single 1)) := by
  rw [nativeSlot_single, nativeSlot_single]
  change coordinates (nativeSlot P i t) ∈ openSegment ℝ
    (coordinates (patchCorner P i)) (coordinates (patchCorner P (i + 1)))
  rw [openSegment_eq_image]
  refine ⟨t.weights 1, ⟨ht 1, by linarith only [ht 0, t.total_fin_two]⟩, ?_⟩
  exact (slot_coordinates P i t).symm

end Bolza.TorusSideHandleAffineSlots
