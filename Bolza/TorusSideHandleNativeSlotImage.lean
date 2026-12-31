/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.TorusSideHandleAffineSlots
import all Bolza.TorusSideHandleAffineSlots
import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsEdgeInterval
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

@[expose] public section
set_option autoImplicit false

namespace Bolza.TorusSideHandleNativeSlotImage

open Set Convexity PaperSkeleton.Model PaperSkeleton.BersDraft
open CutMeshCellRealization CutMeshTriangleBoundary CutTopologyTriangleProjection
open CutMeshEqualityPantsEdgeInterval
open ThinPartNativeHalfspaces ThinPartFanTriangles ThinPartFanMeasure
open TorusSideHandleAffineSlots TorusSideHandleClosedCorners
open scoped UpperHalfPlane

variable {X : Surface}

private theorem slot_endpoints (P : TrianglePatch X) (i : Fin 3) :
    nativeSlot P i (StdSimplex.single 0) = patchCorner P i ∧
      nativeSlot P i (StdSimplex.single 1) = patchCorner P (i + 1) := by
  rw [nativeSlot_single, nativeSlot_single]
  simp [sideCorner]

/-- The positive barycentric parameters trace the entire native open
side of the actual affine face map. -/
theorem nativeSlot_image_positiveWeights (P : TrianglePatch X) (i : Fin 3) :
    nativeSlot P i '' positiveWeights = openSpoke
      (nativeSlot P i (StdSimplex.single 0)) (nativeSlot P i (StdSimplex.single 1)) := by
  apply le_antisymm
  · rintro _ ⟨t, ht, rfl⟩
    exact nativeSlot_openSpoke P i ht
  · intro u hu
    rw [(slot_endpoints P i).1, (slot_endpoints P i).2] at hu
    change coordinates u ∈ openSegment ℝ (coordinates (patchCorner P i))
      (coordinates (patchCorner P (i + 1))) at hu
    rw [openSegment_eq_image] at hu
    obtain ⟨s, hs, he⟩ := hu
    let t : EdgeDomain := edgeInterval.symm ⟨s, hs.1.le, hs.2.le⟩
    have ht1 : t.weights 1 = s :=
      (edgeInterval_val t).symm.trans (congrArg Subtype.val (edgeInterval.apply_symm_apply _))
    refine ⟨t, ?_, coordinates_injective ((slot_coordinates P i t).trans ?_)⟩
    · intro j
      fin_cases j
      · change 0 < t.weights 0
        linarith only [t.total_fin_two, ht1, hs.2]
      · change 0 < t.weights 1
        rw [ht1]
        exact hs.1
    · rwa [ht1]

end Bolza.TorusSideHandleNativeSlotImage
