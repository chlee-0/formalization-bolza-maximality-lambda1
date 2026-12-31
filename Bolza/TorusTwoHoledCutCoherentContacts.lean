/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.TorusTwoHoledCutProjectedEdgeContact
public import Bolza.TorusTwoHoledCutProjectedCornerContact
public import Bolza.TorusTwoHoledCutCoherentSlotGeometry
public import Bolza.TorusTwoHoledCutNumberedInteriorCount
import Bolza.TorusTwoHoledCutSignedSlotContact
import Bolza.TorusTwoHoledCutPhysicalReadout

@[expose] public section
set_option autoImplicit false

namespace Bolza.TorusTwoHoledCutCoherentContacts

open Set Topology Convexity PaperSkeleton.Model PaperSkeleton.Geodesics PaperSkeleton.BersDraft
open CutMeshCellRealization CutMeshTriangleBoundary
open TorusTwoHoledCutIndexedCore TorusTwoHoledCutMarkedClipping TorusTwoHoledCutCompatibleCore
open TorusTwoHoledCutLabelledFan TorusTwoHoledCutCoherentFaces TorusTwoHoledCutNumberedLeafReadout
open TorusTwoHoledCutSignedSlotContact TorusTwoHoledCutPhysicalReadout TorusTwoHoledCutNumberedInteriorCount
open TorusTwoHoledCutCoarseSideTransport TorusTwoHoledCutProjectedCornerContact
open TorusTwoHoledCutBoundaryCornerSupport
open TorusTwoHoledCutProjectedEdgeContact TorusTwoHoledCutCoherentSlotGeometry
open TorusSideHandleAffineSlots TorusSideHandleClosedLabels TorusSideHandleClosedIncidence
open scoped UpperHalfPlane

variable {X : Surface} {n : ℕ} {c : Fin n → SimpleGeodesic X} {A : Collars c}
variable {o : ℍ} {P : MarkedClipping c o} {d : ℕ} {C : CompatibleCore A}
variable {L : ClosedFaces C P d} {k : Fin C.core.count} {m : ℕ}

theorem coherent_openSlot_contact_of_upstream (H : Coherence L) (E : Fin m ≃ SideFace L k)
    (images : NativeSlotImages X) (transport : CoarseSideTransport P)
    (boundary : OpenLeafBoundarySide P d) (p r : Fin m × Fin 3)
    (hmeet : (openSlot (numberedFaceMap E) p ∩ openSlot (numberedFaceMap E) r).Nonempty) :
    openSlot (numberedFaceMap E) p = openSlot (numberedFaceMap E) r := by
  apply edge_contact_of_projected_open_slots H E p r hmeet
  obtain ⟨x, ⟨s, hs, hxs⟩, ⟨t, ht, hxt⟩⟩ := hmeet
  have he : sideMap L k (E p.1) (StdSimplex.map (sideCorner p.2) s) =
      sideMap L k (E r.1) (StdSimplex.map (sideCorner r.2) t) := hxs.trans hxt.symm
  obtain ⟨F, hF, _⟩ := exists_physical_readout C k
  have hl := sideMap_readout H (E p.1) F hF (StdSimplex.map (sideCorner p.2) s)
  have hr := sideMap_readout H (E r.1) F hF (StdSimplex.map (sideCorner r.2) t)
  have hproj : X.projection (nativeSlot (L.patch (E p.1).val) p.2 s) =
      X.projection (nativeSlot (L.patch (E r.1).val) r.2 t) :=
    hl.symm.trans ((congrArg F he).trans hr)
  rw [images (L.patch (E p.1).val) p.2, images (L.patch (E r.1).val) r.2]
  exact projected_openSpokes_eq_of_upstream transport boundary (E p.1).val (E r.1).val
    (coherent_slot_is_leaf_edge H (E p.1).val p.2) (coherent_slot_is_leaf_edge H (E r.1).val r.2)
    (nativeSlot_openSpoke (L.patch (E p.1).val) p.2 hs)
    (nativeSlot_openSpoke (L.patch (E r.1).val) r.2 ht) hproj

theorem coherent_corner_avoids_openSlot_of_upstream (H : Coherence L) (E : Fin m ≃ SideFace L k)
    (images : NativeSlotImages X) (transport : CoarseSideTransport P)
    (boundary : OpenLeafBoundarySide P d) (root : CoarseVertexAvoidsOpenSide P)
    (p r : Fin m × Fin 3) :
    cornerPoint (numberedFaceMap E) p ∉ openSlot (numberedFaceMap E) r := by
  intro h
  have hp := projected_corner_contact H E p r h
  rw [images (L.patch (E r.1).val) r.2] at hp
  obtain ⟨v, hv, he⟩ := hp
  exact projected_corner_avoids_refined_edge_of_upstream transport boundary root (E p.1).val (E r.1).val
    (coherent_corner_is_leaf_vertex H (E p.1).val p.2) (coherent_slot_is_leaf_edge H (E r.1).val r.2)
    hv he.symm

/-- The vertex-avoidance field of the canonical affine mesh follows
on the same labels from exclusion of a corner from an open slot. -/
theorem numbered_vertex_avoids_edges {Y : Type} [TopologicalSpace Y] (G : Fin m → C(FaceDomain, Y))
    (hvertex : ∀ p r, cornerPoint G p ∉ openSlot G r) :
    ∀ a b, vertexPoint G a ∉ edgeMap G b '' positiveWeights := by
  intro a b hb
  obtain ⟨p, hp⟩ := ((vertexNumber G).symm a).property
  apply hvertex p (edgeRepresentative G b)
  have he : cornerPoint G p = vertexPoint G a := hp
  rw [he]
  exact hb

end Bolza.TorusTwoHoledCutCoherentContacts
