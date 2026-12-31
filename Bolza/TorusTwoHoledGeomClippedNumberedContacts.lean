/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.TorusTwoHoledGeomClippedSubedgeTransport
public import Bolza.TorusSideHandleClosedIncidence
import Bolza.PaperSkeleton.BersDraft.CutMeshExistParentInteriorVertex

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.TorusTwoHoledGeomClippedNumberedContacts

open Set Topology Convexity PaperSkeleton.Model PaperSkeleton.Geodesics
open PaperSkeleton.BersDraft.CutMeshCellRealization
open PaperSkeleton.BersDraft.CutMeshTriangleBoundary
open PaperSkeleton.BersDraft.CutMeshExistRefinedFaceLabels (nativeCorner)
open PaperSkeleton.BersDraft.CutMeshExistParentInteriorVertex (nativeCorner_mem_vertexSet)
open PaperSkeleton.BersDraft.CutMeshEqualityPantsNativeEdgeSupport
open PaperSkeleton.BersDraft.CutMeshEqualityPantsNativeHeight (vertexSet)
open TorusTwoHoledCutIndexedCore TorusTwoHoledCutCompatibleCore TorusTwoHoledCutMarkedClipping
open TorusTwoHoledCutClippedRefinement TorusTwoHoledCutClosedLeaf
open TorusSideHandleClosedLabels TorusSideHandleClosedIncidence
open TorusTwoHoledGeomClippedFaceSelection TorusTwoHoledGeomClippedFanCompletion
open TorusTwoHoledGeomClippedLeafParameters TorusTwoHoledGeomClippedParentReadout
open TorusTwoHoledGeomClippedParentSides TorusTwoHoledGeomClippedSubedgeTransport
open scoped UpperHalfPlane

variable {X : Surface} {n : ℕ} {c : Fin n → SimpleGeodesic X} {A : Collars c}
variable {o : ℍ} {C : CompatibleCore A} {M : MarkedClipping c o} {d f : ℕ} {k : Fin C.core.count}

private def nativeOpenImage (S : ClippedFaceSelection C M d) (q : RefinedFace M d) (i : Fin 3) :
    Set X.carrier :=
  (fun u : q.2.val.region => parentCutPoint S q.1 (leafInParent q u)) ''
    (Subtype.val ⁻¹' slotOpenSpoke q.2.val i)

private theorem open_slot_image_eq_native (S : ClippedFaceSelection C M d)
    (E : Fin f ≃ SideLeaf S k) (p : Fin f × Fin 3) :
    (Subtype.val : C.core.piece k → X.carrier) '' openSlot (numberedLeafMap S E) p =
      nativeOpenImage S (E p.1).val p.2 := by
  let q := E p.1
  let l := q.val
  ext x
  constructor
  · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    let w := leafChart l (StdSimplex.map (sideCorner p.2) t)
    have hmem : w.val ∈ slotOpenSpoke l.2.val p.2 :=
      (leafChart_open_slot S l p.2).le ⟨t, ht, rfl⟩
    exact ⟨w, hmem, (side_leaf_map_val S k q _).symm⟩
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨t, ht, he⟩ := (leafChart_open_slot S l p.2).symm.le hw
    refine ⟨slotMap (numberedLeafMap S E) p t, ⟨t, ht, rfl⟩, ?_⟩
    exact (side_leaf_map_val S k q _).trans
      (congrArg (fun u : l.2.val.region => parentCutPoint S l.1 (leafInParent l u)) (Subtype.ext he))

private theorem native_open_images_eq (S : ClippedFaceSelection C M d) (hS : OriginalSlotSewing S)
    (q r : RefinedFace M d) (i j : Fin 3)
    (h : (nativeOpenImage S q i ∩ nativeOpenImage S r j).Nonempty) :
    nativeOpenImage S q i = nativeOpenImage S r j := by
  obtain ⟨_, ⟨u, hu, huX⟩, ⟨v, hv, hvX⟩⟩ := h
  have hq := native_corner_edge q.2.val i
  have hr := native_corner_edge r.2.val j
  obtain ⟨g, hImage, hReadout⟩ := clipped_open_subedges_transport S hS hq hr u v hu hv (huX.trans hvX.symm)
  have he : (g : ℍ ≃ᵢ ℍ) '' slotOpenSpoke q.2.val i = slotOpenSpoke r.2.val j := hImage
  ext y
  constructor
  · rintro ⟨w, hw, rfl⟩
    have hw' := he.le ⟨w.val, hw, rfl⟩
    let z : r.2.val.region := ⟨(g : ℍ ≃ᵢ ℍ) w.val,
      slotSpoke_subset_region _ _ (slotOpenSpoke_subset_slotSpoke _ _ hw')⟩
    exact ⟨z, hw', (hReadout w z hw rfl).symm⟩
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨w, hw, hwz⟩ := he.symm.le hz
    let a : q.2.val.region := ⟨w, slotSpoke_subset_region _ _ (slotOpenSpoke_subset_slotSpoke _ _ hw)⟩
    exact ⟨a, hw, hReadout a z hw hwz⟩

/-- Equality of touching open slots holds on the canonical finite
numbering of the chosen closed leaf maps. -/
theorem numbered_open_slot_contact (S : ClippedFaceSelection C M d) (E : Fin f ≃ SideLeaf S k)
    (hS : OriginalSlotSewing S) (p r : Fin f × Fin 3)
    (h : (openSlot (numberedLeafMap S E) p ∩ openSlot (numberedLeafMap S E) r).Nonempty) :
    openSlot (numberedLeafMap S E) p = openSlot (numberedLeafMap S E) r := by
  apply (Subtype.val_injective : Function.Injective (Subtype.val : C.core.piece k → X.carrier)).image_injective
  rw [open_slot_image_eq_native, open_slot_image_eq_native]
  apply native_open_images_eq S hS
  obtain ⟨z, hp, hr⟩ := h
  refine ⟨z.val, ?_, ?_⟩
  · rw [← open_slot_image_eq_native S E p]
    exact ⟨z, hp, rfl⟩
  · rw [← open_slot_image_eq_native S E r]
    exact ⟨z, hr, rfl⟩

private theorem numbered_corner_avoids_open_slot (S : ClippedFaceSelection C M d)
    (E : Fin f ≃ SideLeaf S k) (hS : OriginalSlotSewing S) (p r : Fin f × Fin 3) :
    cornerPoint (numberedLeafMap S E) r ∉ openSlot (numberedLeafMap S E) p := by
  intro he
  have h : (cornerPoint (numberedLeafMap S E) r).val ∈ nativeOpenImage S (E p.1).val p.2 := by
    rw [← open_slot_image_eq_native S E p]
    exact ⟨_, he, rfl⟩
  obtain ⟨u, hu, huX⟩ := h
  let q := (E p.1).val
  let q' := (E r.1).val
  let v := leafChart q' (StdSimplex.single r.2)
  have hv : v.val ∈ vertexSet q'.2.val := by
    change (leafChart q' (StdSimplex.single r.2)).val ∈ vertexSet q'.2.val
    rw [leafChart_vertex]
    exact nativeCorner_mem_vertexSet q'.2.val r.2
  exact clipped_vertex_avoids_open_subedge S hS (native_corner_edge q.2.val p.2) u v hu hv
    (huX.trans (side_leaf_map_val S k (E r.1) _))

/-- No numbered vertex belongs to an open edge. The representative
selection for each edge uses its original open slot image. -/
theorem numbered_vertex_avoids_open_edge (S : ClippedFaceSelection C M d)
    (E : Fin f ≃ SideLeaf S k) (hS : OriginalSlotSewing S)
    (a : Fin (Nat.card (VertexLabel (numberedLeafMap S E))))
    (b : Fin (Nat.card (EdgeLabel (numberedLeafMap S E)))) :
    vertexPoint (numberedLeafMap S E) a ∉ edgeMap (numberedLeafMap S E) b '' positiveWeights := by
  let G := numberedLeafMap S E
  obtain ⟨r, hr⟩ := ((vertexNumber G).symm a).property
  have he : cornerPoint G r = vertexPoint G a := hr
  intro ha
  exact numbered_corner_avoids_open_slot S E hS (edgeRepresentative G b) r (he.symm ▸ ha)

end Bolza.TorusTwoHoledGeomClippedNumberedContacts
