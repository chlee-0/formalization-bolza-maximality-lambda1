/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutMeshExistSignedLiftCover
import Bolza.PaperSkeleton.BersDraft.CutMeshExistCuffFacePatch
import Bolza.PaperSkeleton.BersDraft.CutTopologyPolygonClosedIncidence
import Bolza.PaperSkeleton.ClosedGeodesicsLoops

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshExistDevelopedBankGerm

open Set Filter Topology Metric Model Geodesics
open ClosedGeodesicsLoops (projection_invariant)
open CutMeshClosedFan CutMeshFaceFibres CutMeshPolygonMarks CutMeshExistCuffFacePatch
open CutMeshExistRefinedFaces CutMeshExistRefinedGraphCover CutMeshExistSignedLiftCover
open CutTopologyCuffAxes CutTopologyCuffCylinder CutTopologyCutCore CutTopologyTruncation
open CutTopologyPolygonClosedMap CutTopologyPolygonClosedIncidence CutTopologyPolygonInteriorDomain
open CutTopologySignedTubeExtension CutTopologySignedEdgeCopies
open ThinPartNativeHalfspaces
open scoped UpperHalfPlane

variable {X : Surface} {c : Fin 3 → SimpleGeodesic X}
variable {A : CuffAxes c} {D : CuffCollars c} {o : ℍ}
variable {P : MarkedPolygonFamily A D o} {k : Fin P.core.count} {n : ℕ}

/-- A closed native fan face meeting a signed cuff stays on that weak
side near its contact, including along its boundary. -/
theorem closedFace_signedLift_germ (P : MarkedPolygonFamily A D o)
    (q : FanFace P) (w : faceDomain P q) (b : Fin 3 × Bool)
    (hb : closedFaceMap P q w ∈ boundary D b) :
    ∀ᶠ u in 𝓝 w.val, u ∈ faceDomain P q → u ∈ signedLiftDomain D b := by
  let p := fanPolygonPoint P q w
  have hc := projection_mem_cuff_of_closedFace_label P q w b hb
  have hproj : polygonProjection p = X.projection w.val :=
    congrArg X.projection (polygonLift_fanPolygonPoint P q w)
  obtain ⟨S, hSi, hp⟩ := exists_signedPatch D (P.center q.1).property.1
    (P.center q.1).property.2 p b.1 (cuff_subset_tube D b.1 (hproj.symm ▸ hc))
  have hSCore : polygonProjection p ∈ range (c S.cuff).path := hSi.symm ▸ (hproj.symm ▸ hc)
  have hSB : closedFaceMap P q w ∈ boundary D (S.cuff, S.sign) := by
    change (P.closedMap q.1).map p ∈ _
    rw [closedMap_at_cuff (P.closedMap q.1) S ⟨p, hp⟩ hSCore]
    exact mem_range_self _
  have hlabel : (S.cuff, S.sign) = b := by
    by_contra hne
    exact Set.disjoint_left.mp (boundary_pairwise_disjoint D hne) hSB hb
  obtain ⟨O, hO, hS⟩ := IsInducing.subtypeVal.isOpen_iff.mp S.open_domain
  have hwO : coordinates w.val ∈ O := by
    have h : p ∈ Subtype.val ⁻¹' O := hS.symm ▸ hp
    exact h
  filter_upwards [(hO.preimage coordinates_continuous).mem_nhds hwO] with u hu huq
  let v : faceDomain P q := ⟨u, huq⟩
  let p' := fanPolygonPoint P q v
  have hv : p' ∈ S.domain := hS ▸ (show p' ∈ Subtype.val ⁻¹' O from hu)
  have he : polygonProjection p' = X.projection u :=
    congrArg X.projection (polygonLift_fanPolygonPoint P q v)
  have hU : u ∈ signedLiftDomain D (S.cuff, S.sign) := by
    have h := S.inTube ⟨p', hv⟩
    refine ⟨he ▸ h, ?_⟩
    have hy : (⟨X.projection u, he ▸ h⟩ : D.tube S.cuff) = ⟨polygonProjection p', h⟩ :=
      Subtype.ext he.symm
    rw [hy]
    exact S.signed ⟨p', hv⟩
  exact hlabel ▸ hU

/-- A descendant developed through the given signed cut point stays on
that lifted side near its center. -/
theorem developed_signedLift_germ (s : RefinedFace P k n) (g : X.group)
    (z : ℍ) (b : Fin 3 × Bool) {y : X.carrier}
    (hy : y ∈ boundary D b) (hg : (z, y) ∈ refinedGraph s g) :
    ∀ᶠ u in 𝓝 z, u ∈ (g : ℍ ≃ᵢ ℍ) '' s.2.val.region → u ∈ signedLiftDomain D b := by
  obtain ⟨w, hw⟩ := hg
  have hz : (g : ℍ ≃ᵢ ℍ) w.val = z := congrArg Prod.fst hw
  have hwcut : closedFaceMap P s.1.val (parentPoint s w) = y := congrArg Prod.snd hw
  have hwB : closedFaceMap P s.1.val (parentPoint s w) ∈ boundary D b := by
    rw [hwcut]
    exact hy
  let G : ℍ ≃ᵢ ℍ := g
  have hzw : G.symm z = w.val := (congrArg G.symm hz).symm.trans (G.symm_apply_apply _)
  have hnear := closedFace_signedLift_germ P s.1.val (parentPoint s w) b hwB
  have hf : Tendsto G.symm (𝓝 z) (𝓝 w.val) := by
    rw [← hzw]
    exact G.symm.continuous.continuousAt
  filter_upwards [hf.eventually hnear] with u hU hu
  obtain ⟨t, ht, rfl⟩ := hu
  have hT : G.symm (G t) ∈ faceDomain P s.1.val := by
    rw [G.symm_apply_apply]
    exact refinedFace_region_subset s ht
  have hB : G.symm (G t) ∈ signedLiftDomain D b := hU hT
  rw [G.symm_apply_apply] at hB
  obtain ⟨htube, hsign⟩ := hB
  have he : X.projection (G t) = X.projection t := projection_invariant X g t
  refine ⟨he.symm ▸ htube, ?_⟩
  have hy' : (⟨X.projection (G t), he.symm ▸ htube⟩ : D.tube b.1) =
      ⟨X.projection t, htube⟩ := Subtype.ext he
  rw [hy']
  exact hsign

end Bolza.PaperSkeleton.BersDraft.CutMeshExistDevelopedBankGerm
