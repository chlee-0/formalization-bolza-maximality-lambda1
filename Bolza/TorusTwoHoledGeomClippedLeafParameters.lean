/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.TorusTwoHoledGeomClippedFanCompletion
public import Bolza.PaperSkeleton.BersDraft.CutMeshExistRefinedFaceLabels
public import Bolza.TorusSideHandleAffineSlots
import all Bolza.TorusSideHandleAffineSlots
import Bolza.TorusTwoHoledCutInjectiveLeaves
import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsEdgeInterval
import Bolza.PaperSkeleton.BersDraft.CutMeshExistParentInteriorVertex
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.TorusTwoHoledGeomClippedLeafParameters

open Set Topology Convexity PaperSkeleton.Model PaperSkeleton.Geodesics
open PaperSkeleton.BersDraft.CutMeshCellRealization
open PaperSkeleton.BersDraft.CutMeshTriangleBoundary
open PaperSkeleton.BersDraft.CutMeshExistNativeSimplex
open PaperSkeleton.BersDraft.CutMeshExistRefinedFaceLabels (nativeCorner)
open PaperSkeleton.BersDraft.CutMeshEqualityPantsEdgeInterval
open PaperSkeleton.BersDraft.CutMeshEqualityPantsNativeRefinement
open PaperSkeleton.BersDraft.CutMeshEqualityPantsNativeRefinementBoundary
open PaperSkeleton.BersDraft.CutTopologyTriangleProjection
open ThinPartNativeHalfspaces
open TorusTwoHoledCutIndexedCore TorusTwoHoledCutCompatibleCore TorusTwoHoledCutMarkedClipping
open TorusTwoHoledCutClippedRefinement TorusTwoHoledCutClippedTriangles TorusTwoHoledCutClosedLeaf
open TorusTwoHoledCutInjectiveLeaves
open TorusSideHandleAffineSlots TorusSideHandleAffineCompression TorusSideHandleAffineFaceLift
open TorusSideHandleClosedCorners
open TorusTwoHoledGeomClippedFaceSelection TorusTwoHoledGeomClippedFanCompletion
open scoped UpperHalfPlane

variable {X : Surface} {n : ℕ} {c : Fin n → SimpleGeodesic X} {A : Collars c}
variable {o : ℍ} {C : CompatibleCore A} {M : MarkedClipping c o} {d f : ℕ}
variable {k : Fin C.core.count}

theorem numbered_leaf_injective (S : ClippedFaceSelection C M d) (E : Fin f ≃ SideLeaf S k)
    (j : Fin f) : Function.Injective (numberedLeafMap S E j) :=
  simplexMap_injective C (E j).val (S.polygon (E j).val.1.1) k
    (fun u hu => (E j).property ▸ S.side (E j).val.1.1 u hu) (S.patch (E j).val)
    (S.ordered (E j).val).1 (S.ordered (E j).val).2.1 (S.ordered (E j).val).2.2

theorem native_corner_edge (T : NativeTriangle) (i : Fin 3) :
    s(nativeCorner T i, nativeCorner T (i + 1)) ∈ triangleEdges T := by
  fin_cases i
  · exact mem_insert _ _
  · exact mem_insert_of_mem _ (mem_insert _ _)
  · exact mem_insert_of_mem _ (mem_insert_of_mem _ (mem_singleton _))

theorem leafChart_vertex (q : RefinedFace M d) (i : Fin 3) :
    (leafChart q (StdSimplex.single i)).val = nativeCorner q.2.val i :=
  nativeSimplexChart_corner _ _ _
    (NativeTriangle.descendant_det_ne (triangle_nondegenerate M q.1) q.2.property) i

private theorem leafChart_eq_patchParam (S : ClippedFaceSelection C M d)
    (q : RefinedFace M d) (t : FaceDomain) :
    (leafChart q t).val = patchParam (S.patch q) t := by
  apply coordinates_injective
  calc
    coordinates (leafChart q t).val =
        PaperSkeleton.BersDraft.CutMeshTriangleCoordinates.faceAffine q.2.val.x q.2.val.y q.2.val.z
          (t.weights 1, t.weights 2) :=
      nativeSimplexChart_coordinates _ _ _
        (NativeTriangle.descendant_det_ne (triangle_nondegenerate M q.1) q.2.property) t
    _ = coordinates (patchParam (S.patch q) t) := by
      change _ = coordinates (affineFaceLift (S.patch q).x (S.patch q).p (S.patch q).q t)
      rw [affineFaceLift_coordinates, (S.ordered q).1, (S.ordered q).2.1, (S.ordered q).2.2]

private theorem native_slot_image (P : TrianglePatch X) (i : Fin 3) :
    nativeSlot P i '' positiveWeights = openSpoke (patchCorner P i) (patchCorner P (i + 1)) := by
  apply le_antisymm
  · rintro _ ⟨t, ht, rfl⟩
    have h0 : sideCorner i (0 : Fin 2) = i := by simp [sideCorner]
    have h1 : sideCorner i (1 : Fin 2) = i + 1 := by simp [sideCorner]
    simpa only [nativeSlot_single, h0, h1] using nativeSlot_openSpoke P i ht
  · intro u hu
    change coordinates u ∈ openSegment ℝ (coordinates (patchCorner P i))
      (coordinates (patchCorner P (i + 1))) at hu
    rw [openSegment_eq_image] at hu
    obtain ⟨s, hs, hu⟩ := hu
    let v : unitInterval := ⟨s, hs.1.le, hs.2.le⟩
    let t := edgeInterval.symm v
    have h1 : t.weights 1 = s :=
      (edgeInterval_val t).symm.trans (congrArg Subtype.val (edgeInterval.apply_symm_apply v))
    have ht : t ∈ positiveWeights := by
      intro j
      fin_cases j
      · change 0 < t.weights 0
        linarith only [t.total_fin_two, h1, hs.2]
      · change 0 < t.weights 1
        rw [h1]
        exact hs.1
    refine ⟨t, ht, coordinates_injective ?_⟩
    rw [slot_coordinates P i t, h1]
    exact hu

/-- On the actual leaf, positive edge parameters cover the entire native
open spoke between the prescribed consecutive corners. -/
theorem leafChart_open_slot (S : ClippedFaceSelection C M d)
    (q : RefinedFace M d) (i : Fin 3) :
    (fun t : EdgeDomain => (leafChart q (StdSimplex.map (sideCorner i) t)).val) '' positiveWeights =
      openSpoke (nativeCorner q.2.val i) (nativeCorner q.2.val (i + 1)) := by
  have he (j : Fin 3) : patchCorner (S.patch q) j = nativeCorner q.2.val j := by
    rw [← patchParam_single, ← leafChart_eq_patchParam S q, leafChart_vertex]
  have hf : (fun t : EdgeDomain => (leafChart q (StdSimplex.map (sideCorner i) t)).val) =
      ⇑(nativeSlot (S.patch q) i) :=
    funext fun _ => leafChart_eq_patchParam S q _
  rw [hf, native_slot_image, he i, he (i + 1)]

end Bolza.TorusTwoHoledGeomClippedLeafParameters
