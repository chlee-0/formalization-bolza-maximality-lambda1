/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.TorusTwoHoledCutCompressionFormula
public import Bolza.TorusTwoHoledCutIndexedActualCore
import all Bolza.TorusTwoHoledCutIndexedActualCore
import all Bolza.TorusTwoHoledCutIndexedPieceCompression

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.TorusTwoHoledCutCompatibleCore

open Set Topology PaperSkeleton.Model PaperSkeleton.Geodesics
open TorusTwoHoledCutIndexedCore TorusTwoHoledCutIndexedBands TorusTwoHoledCutIndexedSides
open TorusTwoHoledCutIndexedSideFrontier TorusTwoHoledCutIndexedCompactPieces
open TorusTwoHoledCutIndexedActualCore TorusTwoHoledCutIndexedPieceCompression
open TorusTwoHoledCutCompressionFormula

variable {X : Surface} {n : ℕ} {c : Fin n → SimpleGeodesic X} {A : Collars c}

/-- Use the same collar formula for every piece. It then extends
continuously to the two signed banks in the polygon charts. -/
structure CompatibleCore (A : Collars c) where
  core : Core A
  compression : Compression A
  restriction : ∀ (k : Fin core.count) (x : core.side k) (hx : x.val ∈ clearAt A 0),
    (core.compress k x).val = (compression.map ⟨x.val, hx⟩).val

private def restrictCompression (F : Compression A) (k : SideIndex A) :
    ↥(side A k) ≃ₜ ↥(interior (piece A k)) := by
  let U : Set (clearAt A 0) := Subtype.val ⁻¹' side A k
  let V : Set (clearAt A 1) := Subtype.val ⁻¹' interior (piece A k)
  have he : F.map ⁻¹' V = U := by
    ext x
    change (F.map x).val ∈ interior (piece A k) ↔ x.val ∈ side A k
    rw [piece_interior]
    have h := compression_side_iff A k F.map F.preservesHalf x
    exact ⟨fun hx => h.mpr hx.1, fun hx => ⟨h.mp hx, (F.map x).property⟩⟩
  have hU : side A k ⊆ clearAt A 0 :=
    fun x hx => ((mem_side_iff A k x).mp hx).choose
  exact (liftSubset hU).symm.trans
    ((F.map.sets he.symm).trans (liftSubset (piece_interior_subset_clearAt A k)))

private theorem restrictCompression_val (F : Compression A) (k : SideIndex A)
    (x : side A k) (hx : x.val ∈ clearAt A 0) :
    (restrictCompression F k x).val = (F.map ⟨x.val, hx⟩).val := by
  rfl

theorem exists_compatible_core [NeZero n] (A : Collars c) : Nonempty (CompatibleCore A) := by
  obtain ⟨F⟩ := exists_compression_formula A
  letI sideFinite : Finite (SideIndex A) := finite_sides A
  let E := (Finite.equivFin (SideIndex A)).symm
  let D : Core A := {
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
    compress := fun k => restrictCompression F (E k)
    pieceBoundary := fun k => (piece_boundary A (E k)).trans (union_relabel_owner A E k (bank A))
    sideFrontier := fun k => (side_frontier A (E k)).trans
      (union_relabel_owner A E k (fun q => range (c q.1).path)) }
  exact ⟨⟨D, F, fun k x hx => restrictCompression_val F (E k) x hx⟩⟩

end Bolza.TorusTwoHoledCutCompatibleCore
