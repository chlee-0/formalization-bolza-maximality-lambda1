/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutMeshExistSignedNeighborhood
public import Bolza.PaperSkeleton.BersDraft.CutMeshFaceFibres
import Bolza.PaperSkeleton.BersDraft.CutTopologyPolygonClosedIncidence
import Bolza.PaperSkeleton.BersDraft.CutTopologyCoreFrontier

@[expose] public section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshExistCuffFacePatch

open Set Filter Topology Model Geodesics
open CutMeshClosedFan CutMeshFaceFibres CutMeshPolygonFibres CutMeshPolygonMarks
open CutMeshExistSignedNeighborhood
open CutTopologyCuffAxes CutTopologyCuffCylinder CutTopologyCutCore CutTopologyHalfPatches
open CutTopologyPolygonBoundary CutTopologyPolygonClosedIncidence CutTopologyPolygonClosedMap
open CutTopologyPolygonInteriorDomain CutTopologyTruncation
open CutTopologySignedEdgeCopies
open ThinPartNativeHalfspaces
open scoped UpperHalfPlane

variable {X : Surface} {c : Fin 3 → SimpleGeodesic X}
variable {A : CuffAxes c} {D : CuffCollars c} {x : ℍ}

theorem projection_mem_cuff_of_closedFace_label (P : MarkedPolygonFamily A D x)
    (q : FanFace P) (u : faceDomain P q) (a : Fin 3 × Bool)
    (ha : closedFaceMap P q u ∈ boundary D a) : X.projection u.val ∈ range (c a.1).path := by
  let p := fanPolygonPoint P q u
  have hproj : polygonProjection p = X.projection u.val :=
    congrArg X.projection (polygonLift_fanPolygonPoint P q u)
  rcases closedMap_interior_or_signed (P.closedMap q.1) (P.center q.1).property.2 p with
    ⟨_, hI⟩ | ⟨b, hb, he⟩
  · have hF : closedFaceMap P q u ∈ frontier (truncatedCore D) := by
      rw [CutTopologyCoreFrontier.truncatedCore_frontier]
      exact mem_iUnion.mpr ⟨a, ha⟩
    exact (hF.2 hI).elim
  · have hl : closedFaceMap P q u ∈ boundary D b := by
      change (P.closedMap q.1).map p ∈ _
      rw [he]
      exact mem_range_self _
    have h : b = a := by
      by_contra hn
      exact Set.disjoint_left.mp (boundary_pairwise_disjoint D hn) hl ha
    exact hproj ▸ (h ▸ hb)

private theorem signedPatch_pair_eq (P : MarkedPolygonFamily A D x) (q : FanFace P)
    (u : faceDomain P q) (a : Fin 3 × Bool) (ha : closedFaceMap P q u ∈ boundary D a)
    (S : SignedPatch D A x (P.center q.1).val) (hu : fanPolygonPoint P q u ∈ S.domain)
    (hc : polygonProjection (fanPolygonPoint P q u) ∈ range (c S.cuff).path) :
    (S.cuff, S.sign) = a := by
  have hs : closedFaceMap P q u ∈ boundary D (S.cuff, S.sign) := by
    change (P.closedMap q.1).map (fanPolygonPoint P q u) ∈ _
    rw [closedMap_at_cuff (P.closedMap q.1) S ⟨fanPolygonPoint P q u, hu⟩ hc]
    exact mem_range_self _
  by_contra hn
  exact Set.disjoint_left.mp (boundary_pairwise_disjoint D hn) hs ha

/-- Near a cuff contact, all interior points of the same native triangle
project to the strict side specified by its closed cut label. -/
theorem face_interior_projects_to_signedHalf_near (P : MarkedPolygonFamily A D x)
    (q : FanFace P) (u : faceDomain P q) (a : Fin 3 × Bool)
    (ha : closedFaceMap P q u ∈ boundary D a) :
    ∀ᶠ z in 𝓝 u.val, z ∈ interior (faceDomain P q) → X.projection z ∈ signedOpenHalf D a := by
  let p := fanPolygonPoint P q u
  have hc := projection_mem_cuff_of_closedFace_label P q u a ha
  have hproj : polygonProjection p = X.projection u.val :=
    congrArg X.projection (polygonLift_fanPolygonPoint P q u)
  obtain ⟨S, hSi, hp⟩ := exists_signedPatch D (P.center q.1).property.1
    (P.center q.1).property.2 p a.1 (cuff_subset_tube D a.1 (hproj.symm ▸ hc))
  have hlabel := signedPatch_pair_eq P q u a ha S hp (hSi.symm ▸ (hproj.symm ▸ hc))
  obtain ⟨O, hO, hS⟩ := IsInducing.subtypeVal.isOpen_iff.mp S.open_domain
  have huO : coordinates u.val ∈ O := by
    have hh : p ∈ Subtype.val ⁻¹' O := hS.symm ▸ hp
    exact hh
  filter_upwards [(hO.preimage coordinates_continuous).mem_nhds huO] with z hz hzI
  let v : faceDomain P q := ⟨z, interior_subset hzI⟩
  have hvS : fanPolygonPoint P q v ∈ S.domain :=
    hS ▸ (show fanPolygonPoint P q v ∈ Subtype.val ⁻¹' O from hz)
  let y : D.tube S.cuff := ⟨polygonProjection (fanPolygonPoint P q v), S.inTube ⟨_, hvS⟩⟩
  have hy : y.val = X.projection z :=
    congrArg X.projection (polygonLift_fanPolygonPoint P q v)
  have hpos : 0 ≤ signedValue S.sign (CutTopologySignedTubeExtension.tubeRadius D S.cuff y) :=
    S.signed ⟨_, hvS⟩
  have hn : CutTopologySignedTubeExtension.tubeRadius D S.cuff y ≠ 0 := by
    intro hzero
    have hh := (CutTopologySignedTubeExtension.tubeRadius_eq_zero_iff D S.cuff y).mp hzero
    rw [hy] at hh
    exact (CutTopologyPolygonCollarSign.projection_mem_cuffComplement_of_coordinates_mem_interior
      (P.center q.1).property.1 (coordinates_mem_regionInterior_of_mem_faceInterior P q hzI))
      (mem_iUnion.mpr ⟨S.cuff, hh⟩)
  have hne : signedValue S.sign (CutTopologySignedTubeExtension.tubeRadius D S.cuff y) ≠ 0 := by
    cases hs : S.sign <;> simpa [signedValue, hs] using hn
  have hz : y.val ∈ signedOpenHalf D (S.cuff, S.sign) :=
    mem_signedOpenHalf_of_tubeRadius D (S.cuff, S.sign) y (lt_of_le_of_ne hpos hne.symm)
  rw [hy, hlabel] at hz
  exact hz

end Bolza.PaperSkeleton.BersDraft.CutMeshExistCuffFacePatch
