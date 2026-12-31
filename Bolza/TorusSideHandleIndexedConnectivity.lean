/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.TorusTwoHoledCutIndexedCore
public import Bolza.TorusSideHandleDualConnected
import Bolza.TorusSideHandleDeletedInterior

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.TorusSideHandleIndexedConnectivity

open Set Topology PaperSkeleton.Model PaperSkeleton.Geodesics
open PaperSkeleton.BersDraft.CutMeshBase PaperSkeleton.BersDraft.CutMeshCellRealization
open TorusTwoHoledCutIndexedCore
open TorusSideHandleClosedLabels TorusSideHandleDualConnected TorusSideHandleDeletedInterior

variable {X : Surface} {n : ℕ} {c : Fin n → SimpleGeodesic X} {A : Collars c} {D : Core A}
variable {k : Fin D.count} {f : ℕ}

private theorem image_deleted_interior (G : Fin f → C(FaceDomain, D.piece k)) :
    (Subtype.val : D.piece k → X.carrier) ''
      (((Subtype.val : D.piece k → X.carrier) ⁻¹' interior (D.piece k)) \ range (cornerPoint G)) =
      interior (D.piece k) \ ((Subtype.val : D.piece k → X.carrier) '' range (cornerPoint G)) := by
  ext x
  constructor
  · rintro ⟨y, ⟨hy, hv⟩, rfl⟩
    exact ⟨hy, fun ⟨z, hz, he⟩ => hv (Subtype.ext he ▸ hz)⟩
  · rintro ⟨hx, hv⟩
    refine ⟨⟨x, interior_subset hx⟩, ⟨hx, ?_⟩, rfl⟩
    exact fun he => hv ⟨_, he, rfl⟩

/-- The actual compressed open side remains preconnected after deleting
the finitely many vertices of the closed leaf maps. -/
theorem indexed_deleted_interior_preconnected (G : Fin f → C(FaceDomain, D.piece k))
    {U : Set (D.piece k)} (hU : U = (Subtype.val : D.piece k → X.carrier) ⁻¹' interior (D.piece k))
    (hdense : U ⊆ closure (U \ range (cornerPoint G))) :
    IsPreconnected (U \ range (cornerPoint G)) := by
  subst U
  let V := (Subtype.val : D.piece k → X.carrier) '' range (cornerPoint G)
  have hV : V.Finite := (finite_range (cornerPoint G)).image (Subtype.val : D.piece k → X.carrier)
  letI sideConnected : ConnectedSpace (D.side k) := isConnected_iff_connectedSpace.mp (D.sideConnected k)
  have hc : IsConnected (interior (D.piece k)) :=
    isConnected_iff_connectedSpace.mpr ((D.compress k).surjective.connectedSpace (D.compress k).continuous)
  have hd : interior (D.piece k) ⊆ closure (interior (D.piece k) \ V) := by
    intro x hx
    rw [← image_deleted_interior G]
    let p : D.piece k := ⟨x, interior_subset hx⟩
    have hp : p ∈ (Subtype.val : D.piece k → X.carrier) ⁻¹' interior (D.piece k) := hx
    exact image_closure_subset_closure_image continuous_subtypeVal
      ⟨p, hdense hp, rfl⟩
  have hEmb : IsEmbedding (Subtype.val : D.piece k → X.carrier) := IsEmbedding.subtypeVal
  apply hEmb.isInducing.isPreconnected_image.mp
  rw [image_deleted_interior G]
  exact preconnected_open_sdiff_finite X isOpen_interior hc.isPreconnected hV hd

/-- The indexed dual uses the actual interior of the compact piece and
the edge labels of its closed simplex maps. -/
theorem indexed_dual_connected (G : Fin f → C(FaceDomain, D.piece k))
    (hcover : (⋃ q, range (G q)) = univ)
    (hpos : ∀ q (t : FaceDomain), t ∈ positiveWeights → (G q t).val ∈ interior (D.piece k))
    (hff : Pairwise fun q r => Disjoint (G q '' positiveWeights) (G r '' positiveWeights))
    (hfs : ∀ q p, Disjoint (G q '' positiveWeights) (range (slotMap G p)))
    (hss : ∀ p r, (openSlot G p ∩ openSlot G r).Nonempty → openSlot G p = openSlot G r) :
    (dual (faceEdge G)).Connected := by
  let U := (Subtype.val : D.piece k → X.carrier) ⁻¹' interior (D.piece k)
  have hUN : U.Nonempty := by
    obtain ⟨x, hx⟩ := (D.sideConnected k).nonempty
    let y := D.compress k ⟨x, hx⟩
    exact ⟨⟨y.val, interior_subset y.property⟩, y.property⟩
  have hC : U ⊆ ⋃ q, range (G q) := by
    rw [hcover]
    exact subset_univ U
  have hP (q : Fin f) : G q '' positiveWeights ⊆ U := by
    rintro _ ⟨t, ht, rfl⟩
    exact hpos q t ht
  have hd := indexed_deleted_interior_preconnected G (U := U) rfl (positive_faces_dense_in_cover G hC hP hfs)
  exact dual_connected_of_deleted G hUN hd hC hP hff hfs hss

end Bolza.TorusSideHandleIndexedConnectivity
