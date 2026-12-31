/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutTopologyPolygonClosedMap

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutTopologyPolygonClosedIncidence

open Set Topology Model Geodesics
open CutTopologyCuffAxes CutTopologyCuffCylinder CutTopologyDirichletChambers CutTopologyCutCore
open CutTopologyPolygonBoundary CutTopologyPolygonInteriorDomain CutTopologyPolygonClosedMap
open CutTopologySignedTubeExtension CutTopologySignedEdgeCopies CutTopologyTruncation
open CutTopologyCoreComponents ThinPartNativeHalfspaces
open scoped UpperHalfPlane

variable {X : Surface} {c : Fin 3 → SimpleGeodesic X} {A : CuffAxes c} {D : CuffCollars c} {x z : ℍ}
variable {C : CutCore D} {hz : z ∈ cellWithoutCuffs c x}

/-- At a cuff the polygon extension is given by the corresponding signed boundary point. -/
theorem closedMap_at_cuff (F : ClosedMap (A := A) C hz)
    (P : SignedPatch D A x z) (p : P.domain) (hp : polygonProjection p.val ∈ range (c P.cuff).path) :
    F.map p.val = signedCuffPoint D P.cuff P.sign ⟨polygonProjection p.val, hp⟩ :=
  (F.onPatch P p).trans (signedTubeExtension_at_cuff D P.cuff P.sign ⟨polygonProjection p.val, hp⟩)

/-- On an overlap at the cuff, the two local polygon signs are equal. -/
theorem signedPatch_sign_eq (F : ClosedMap (A := A) C hz)
    (P Q : SignedPatch D A x z) (hPQ : P.cuff = Q.cuff) (p : weakRegion A x z)
    (hp : p ∈ P.domain) (hq : p ∈ Q.domain) (hc : polygonProjection p ∈ range (c P.cuff).path) :
    P.sign = Q.sign := by
  by_contra hne
  have hlabel : (P.cuff, P.sign) ≠ (Q.cuff, Q.sign) := fun h => hne (congrArg Prod.snd h)
  have hc' : polygonProjection p ∈ range (c Q.cuff).path := hPQ ▸ hc
  have hleft : F.map p ∈ boundary D (P.cuff, P.sign) := by
    rw [closedMap_at_cuff F P ⟨p, hp⟩ hc]
    exact mem_range_self _
  have hright : F.map p ∈ boundary D (Q.cuff, Q.sign) := by
    rw [closedMap_at_cuff F Q ⟨p, hq⟩ hc']
    exact mem_range_self _
  exact Set.disjoint_left.mp (boundary_pairwise_disjoint D hlabel) hleft hright

/-- Off the cuffs, the closed maps induce exactly the original projection identifications. -/
theorem closedMap_eq_iff_offCuff {w : ℍ} {hw : w ∈ cellWithoutCuffs c x}
    (F : ClosedMap (A := A) C hz) (G : ClosedMap (A := A) C hw)
    (p : weakRegion A x z) (q : weakRegion A x w)
    (hp : polygonProjection p ∈ cuffComplement c) (hq : polygonProjection q ∈ cuffComplement c) :
    F.map p = G.map q ↔ polygonProjection p = polygonProjection q := by
  rw [F.offCuff p hp, G.offCuff q hq]
  constructor
  · intro he
    exact congrArg Subtype.val (C.compression.injective (Subtype.ext he))
  · intro he
    exact congrArg (fun u : cuffComplement c => (C.compression u).val) (Subtype.ext he)

/-- On the same signed cuff, projected points identify under the two closed maps. -/
theorem closedMap_eq_of_same_signed_cuff {w : ℍ} {hw : w ∈ cellWithoutCuffs c x}
    (F : ClosedMap (A := A) C hz) (G : ClosedMap (A := A) C hw)
    (P : SignedPatch D A x z) (Q : SignedPatch D A x w)
    (hi : P.cuff = Q.cuff) (hb : P.sign = Q.sign) (p : P.domain) (q : Q.domain)
    (hp : polygonProjection p.val ∈ range (c P.cuff).path)
    (hq : polygonProjection q.val ∈ range (c Q.cuff).path)
    (he : polygonProjection p.val = polygonProjection q.val) : F.map p.val = G.map q.val := by
  rw [closedMap_at_cuff F P p hp, closedMap_at_cuff G Q q hq]
  have h (i j : Fin 3) (b d : Bool) (hij : i = j) (hbd : b = d)
      (hpi : polygonProjection p.val ∈ range (c i).path)
      (hqj : polygonProjection q.val ∈ range (c j).path) :
      signedCuffPoint D i b ⟨polygonProjection p.val, hpi⟩ =
        signedCuffPoint D j d ⟨polygonProjection q.val, hqj⟩ := by
    subst j
    subst d
    exact congrArg (signedCuffPoint D i b) (Subtype.ext he)
  exact h _ _ _ _ hi hb hp hq

/-- All faces in one polygon land in a single compact cut component. -/
theorem closedMap_range_subset_piece (F : ClosedMap (A := A) C hz)
    (hz' : coordinates z ∈ interior (weakRegion A x z)) :
    ∃ k : Fin C.count, range F.map ⊆ C.piece k := by
  let S := F.map '' interiorDomain A x z
  have hpre : IsPreconnected S :=
    interiorDomain_preconnected.image F.map F.continuous_map.continuousOn
  have hcore : S ⊆ truncatedCore D := by
    rintro _ ⟨p, hp, rfl⟩
    let hc := polygonProjection_mem_complement hz ⟨p, hp⟩
    rw [F.offCuff p hc]
    exact interior_subset (C.compression ⟨polygonProjection p, hc⟩).property
  let p : weakRegion A x z := ⟨coordinates z, interior_subset hz'⟩
  have hp : F.map p ∈ S := mem_image_of_mem _ hz'
  obtain ⟨k, hk⟩ : ∃ k, F.map p ∈ C.piece k := by
    apply mem_iUnion.mp
    rw [C.piece_union]
    exact hcore hp
  have hk' : C.piece k = connectedComponentIn (truncatedCore D) (F.map p) := by
    obtain ⟨hm, he⟩ := (mem_coreComponent_iff D (C.label k) (F.map p)).mp hk
    change coreComponent D (C.label k) = _
    rw [← he, coreComponent, connectedComponents_preimage_singleton, connectedComponentIn_eq_image hm]
  have hsub : S ⊆ C.piece k := hk'.symm ▸ hpre.subset_connectedComponentIn hp hcore
  refine ⟨k, ?_⟩
  rintro _ ⟨q, rfl⟩
  apply closure_minimal hsub (C.piece_compact k).isClosed
  exact image_closure_subset_closure_image F.continuous_map
    (mem_image_of_mem _ (interiorDomain_dense hz' q))

end Bolza.PaperSkeleton.BersDraft.CutTopologyPolygonClosedIncidence
