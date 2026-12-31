/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.TorusTwoHoledGeomClippedParentReadout
public import Bolza.TorusTwoHoledGeomClippedLeafParameters
public import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsNativeRefinedIncidence

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.TorusTwoHoledGeomClippedParentSides

open Set Topology PaperSkeleton.Model PaperSkeleton.Geodesics
open PaperSkeleton.BersDraft.CutMeshTriangleBoundary
open PaperSkeleton.BersDraft.CutMeshExistRefinedFaceLabels (nativeCorner)
open PaperSkeleton.BersDraft.CutMeshEqualityPantsNativeRefinement
open PaperSkeleton.BersDraft.CutMeshEqualityPantsNativeRefinementBoundary
open PaperSkeleton.BersDraft.CutMeshEqualityPantsNativeChildSide
open PaperSkeleton.BersDraft.CutMeshEqualityPantsNativeEdgeSupport
open PaperSkeleton.BersDraft.CutMeshEqualityPantsNativeHeight (vertexSet)
open PaperSkeleton.BersDraft.CutMeshEqualityPantsNativeRefinedVertex
open PaperSkeleton.BersDraft.CutMeshEqualityPantsNativeSideConverse (edge_end_ne)
open TorusTwoHoledCutIndexedCore TorusTwoHoledCutCompatibleCore TorusTwoHoledCutMarkedClipping
open TorusTwoHoledCutClippedTriangles TorusTwoHoledCutClippedRefinement
open TorusTwoHoledGeomClippedFaceSelection TorusTwoHoledGeomClippedLeafParameters
open TorusTwoHoledGeomClippedParentReadout
open ThinPartFanMeasure ThinPartTriangleSquare
open scoped UpperHalfPlane

def slotSpoke (T : NativeTriangle) (i : Fin 3) : Set ℍ :=
  spoke (nativeCorner T i) (nativeCorner T (i + 1))

def slotOpenSpoke (T : NativeTriangle) (i : Fin 3) : Set ℍ :=
  openSpoke (nativeCorner T i) (nativeCorner T (i + 1))

theorem slotSpoke_subset_region (T : NativeTriangle) (i : Fin 3) : slotSpoke T i ⊆ T.region :=
  edge_spoke_subset_region (native_corner_edge T i)

theorem slotOpenSpoke_subset_slotSpoke (T : NativeTriangle) (i : Fin 3) :
    slotOpenSpoke T i ⊆ slotSpoke T i :=
  openSpoke_subset_spoke _ _

private theorem exists_slotSpoke_of_boundary {T : NativeTriangle}
    (hd : determinant T.x T.y T.z ≠ 0) {u : ℍ}
    (hu : u ∈ T.region) (hi : u ∉ interior T.region) : ∃ i, u ∈ slotSpoke T i := by
  have hs := (triangle_sdiff_interior_eq_spokes T.x T.y T.z hd).le ⟨hu, hi⟩
  rcases hs with h | h | h
  · exact ⟨0, h⟩
  · exact ⟨1, h⟩
  · exact ⟨2, (spoke_symm T.x T.z).le h⟩

variable {X : Surface} {n : ℕ} {c : Fin n → SimpleGeodesic X} {A : Collars c}
variable {o : ℍ} {C : CompatibleCore A} {M : MarkedClipping c o} {d : ℕ}

/-- A refined open edge point on a parent boundary belongs to an open
original side. It cannot be a corner of that parent. -/
theorem clipped_open_edge_on_parent_side (q : RefinedFace M d) {a b u : ℍ}
    (he : s(a, b) ∈ triangleEdges q.2.val) (hu : u ∈ openSpoke a b)
    (hi : u ∉ interior (nativeTriangle M q.1).region) :
    ∃ i, u ∈ slotOpenSpoke (nativeTriangle M q.1) i := by
  let T := nativeTriangle M q.1
  have hd := triangle_nondegenerate M q.1
  have hreg := edge_spoke_subset_region he (openSpoke_subset_spoke a b hu)
  obtain ⟨i, hs⟩ := exists_slotSpoke_of_boundary hd
    (NativeTriangle.descendant_region_subset q.2.property hreg) hi
  have hnv : u ∉ vertexSet T := fun hv =>
    vertex_not_mem_open_edge q.2.val (NativeTriangle.descendant_det_ne hd q.2.property)
      (descendant_parent_vertex d hd q.2.property hv hreg) he hu
  have hp := native_corner_edge T i
  obtain ⟨h₀, h₁⟩ := edge_vertices hp
  have hne := edge_end_ne T hd hp
  exact ⟨i, (openSpoke_eq_sdiff hne).symm.le ⟨hs, fun h => hnv (pair_subset h₀ h₁ h)⟩⟩

/-- Transport at a contact on an original fan side. The equality of cut
readouts retains the signed bank throughout the open side. -/
def OriginalSlotSewing (S : ClippedFaceSelection C M d) : Prop :=
  ∀ (q r : Face M) (i : Fin 3) (u : (nativeTriangle M q).region) (v : (nativeTriangle M r).region),
    u.val ∈ slotOpenSpoke (nativeTriangle M q) i →
    v.val ∉ interior (nativeTriangle M r).region →
    parentCutPoint S q u = parentCutPoint S r v →
    ∃ (j : Fin 3) (g : X.group),
      v.val ∈ slotOpenSpoke (nativeTriangle M r) j ∧
      (g : ℍ ≃ᵢ ℍ) u.val = v.val ∧
      s((g : ℍ ≃ᵢ ℍ) (nativeCorner (nativeTriangle M q) i),
        (g : ℍ ≃ᵢ ℍ) (nativeCorner (nativeTriangle M q) (i + 1))) =
        s(nativeCorner (nativeTriangle M r) j, nativeCorner (nativeTriangle M r) (j + 1)) ∧
      ∀ (w : (nativeTriangle M q).region) (z : (nativeTriangle M r).region),
        w.val ∈ slotOpenSpoke (nativeTriangle M q) i → (g : ℍ ≃ᵢ ℍ) w.val = z.val →
        parentCutPoint S q w = parentCutPoint S r z

end Bolza.TorusTwoHoledGeomClippedParentSides
