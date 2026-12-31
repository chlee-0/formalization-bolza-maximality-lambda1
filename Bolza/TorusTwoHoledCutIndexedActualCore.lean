/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.TorusTwoHoledCutIndexedPieceCompression
public import Bolza.TorusTwoHoledCutIndexedSideFrontier
public import Bolza.TorusTwoHoledCutNativeFanRealization

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.TorusTwoHoledCutIndexedActualCore

open Set Topology PaperSkeleton.Model PaperSkeleton.Geodesics
open TorusTwoHoledCutIndexedCore TorusTwoHoledCutIndexedBands TorusTwoHoledCutIndexedSides
open TorusTwoHoledCutIndexedSideFrontier TorusTwoHoledCutIndexedCompactPieces
open TorusTwoHoledCutIndexedPieceCompression TorusTwoHoledCutIndexedCollars
open TorusTwoHoledCutIndexedFanRealization TorusTwoHoledCutNativeFanRealization

variable {X : Surface} {n : ℕ} {c : Fin n → SimpleGeodesic X}

private theorem union_relabel_owner (A : Collars c) {m : ℕ}
    (E : Fin m ≃ SideIndex A) (k : Fin m) (F : Fin n × Bool → Set X.carrier) :
    (⋃ q : {q : Fin n × Bool // owner A q = E k}, F q.val) =
      ⋃ q : {q : Fin n × Bool // E.symm (owner A q) = k}, F q.val := by
  ext x
  constructor
  · intro hx
    obtain ⟨q, hq⟩ := mem_iUnion.mp hx
    have he : E.symm (owner A q.val) = k :=
      (congrArg E.symm q.property).trans (E.symm_apply_apply k)
    exact mem_iUnion.mpr ⟨⟨q.val, he⟩, hq⟩
  · intro hx
    obtain ⟨q, hq⟩ := mem_iUnion.mp hx
    have he : owner A q.val = E k :=
      (E.apply_symm_apply (owner A q.val)).symm.trans (congrArg E q.property)
    exact mem_iUnion.mpr ⟨⟨q.val, he⟩, hq⟩

/-- Construct the actual indexed core for every nonempty finite family
of collars. Compact pieces are truncations of open components. -/
theorem exists_core [NeZero n] (A : Collars c) : Nonempty (Core A) := by
  letI sideFinite : Finite (SideIndex A) := finite_sides A
  let E := (Finite.equivFin (SideIndex A)).symm
  let compress (k : SideIndex A) := (exists_piece_compressions A k).some
  exact ⟨{
    count := Nat.card (SideIndex A)
    piece := fun k => piece A (E k)
    side := fun k => side A (E k)
    incident := fun q => E.symm (owner A q)
    compactCover := (E.surjective.iUnion_comp (piece A)).trans (piece_union A)
    pieceDisjoint := fun _ _ h => piece_disjoint A (E.injective.ne h)
    pieceCompact := fun k => piece_compact A (E k)
    pieceConnected := fun k => piece_connected A (E k)
    sideOpen := fun k => side_open A (E k)
    sideConnected := fun k => side_connected A (E k)
    sideDisjoint := fun _ _ h => side_disjoint A (E.injective.ne h)
    cover := (E.surjective.iUnion_comp (side A)).trans ((side_union A).trans (clearAt_zero A))
    compress := fun k => compress (E k)
    pieceBoundary := fun k => (piece_boundary A (E k)).trans
      (union_relabel_owner A E k (bank A))
    sideFrontier := fun k => (side_frontier A (E k)).trans
      (union_relabel_owner A E k (fun q => range (c q.1).path)) }⟩

/-- The compact core in the mesh input is now constructed. The remaining
input places the native clipped fans on its actual labelled pieces. -/
theorem fansInCollars_of_actual_core (n : ℕ) [NeZero n]
    (h : ∀ (S : GenusTwo) (c : Fin n → SimpleGeodesic S.val)
      (hd : Pairwise (fun i j => Disjoint (range (c i).path) (range (c j).path))),
      let A := (exists_collars c hd).some
      let D := (exists_core A).some
      ∀ k, Nonempty (NativeFan D k)) :
    FansInCollars n :=
  fansInCollars_of_native_fans n (fun S c hd =>
    ⟨(exists_core (exists_collars c hd).some).some, h S c hd⟩)

end Bolza.TorusTwoHoledCutIndexedActualCore
