/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThetaFamily.DoubleAtlasPieceWindow

@[expose] public section
noncomputable section

namespace Bolza.ThetaFamily.DoubleAtlasCuffPiece

open scoped UpperHalfPlane
open Set Metric
open HyperbolicPolygons.Hexagon HyperbolicPolygons.Lines
open HyperbolicPants.Gluing
open ThetaFamily.DoubleAtlasGeometry ThetaFamily.DoubleAtlasBall ThetaFamily.DoubleAtlasPieceWindow

/-- The cuff-side interior chart has the original coordinates on its
piece, and the source ball avoids the other piece. -/
theorem cuff_piece_half_ball_one_side (H : RightAngledHexagon) (j : Fin 3) (b : Bool) (v : Piece H)
    (hv : v.val ∈ (H.line (cuffIndex j)).carrier)
    (hstrict : v.val ∈ strictOff H {cuffIndex j}) :
    ∃ r > 0, ∃ e : ball (pieceInclusion H b v) r ≃ᵢ ↥(ball v.val r ∩ (H.line (cuffIndex j)).halfPlane),
      (∀ q : Piece H, ∀ hq : pieceInclusion H b q ∈ ball (pieceInclusion H b v) r,
        (e ⟨pieceInclusion H b q, hq⟩).val = q.val) ∧
      ∀ q : Piece H, pieceInclusion H (!b) q ∉ ball (pieceInclusion H b v) r := by
  have hseams : v ∉ seamSet H := by
    intro h
    obtain ⟨i, hi⟩ := mem_iUnion.mp h
    have hn : seamIndex i ∉ ({cuffIndex j} : Set (Fin 6)) :=
      fun h => cuffIndex_ne_seamIndex j i (mem_singleton_iff.mp h).symm
    exact not_mem_side_of_strict H (hstrict (seamIndex i) hn) hi
  obtain ⟨s, hs, hother⟩ := piece_ball_avoids_other H b v hseams
  obtain ⟨R, hR, hball⟩ := Metric.isOpen_iff.mp (strictOff_open H _) _ hstrict
  let r := min s R
  have hr : 0 < r := lt_min hs hR
  have hnot (q : Piece H) : pieceInclusion H (!b) q ∉ ball (pieceInclusion H b v) r :=
    fun hq => hother q (ball_subset_ball (min_le_left _ _) hq)
  have hs' : ball (pieceInclusion H b v) r ⊆ range (pieceInclusion H b) := by
    intro x hx
    have hxOpp : x ∉ range (pieceInclusion H (!b)) := by
      rintro ⟨q, he⟩
      apply hnot q
      rw [he]
      exact hx
    have h : x ∈ range (left H) ∪ range (right H) := by
      rw [range_left_union_right]
      exact mem_univ _
    cases b
    · exact h.resolve_right hxOpp
    · exact h.resolve_left hxOpp
  have hstrict' : ball v.val r ⊆ strictOff H {cuffIndex j} :=
    (ball_subset_ball (min_le_right _ _)).trans hball
  let U := ball v.val r ∩ (H.line (cuffIndex j)).halfPlane
  have hU : U ⊆ ball v.val r ∩ HyperbolicPolygons.Area.region H := by
    intro z hz
    refine ⟨hz.1, mem_region_of_strictOff H {cuffIndex j} (hstrict' hz.1) ?_⟩
    intro k hk
    obtain rfl := mem_singleton_iff.mp hk
    exact hz.2
  have hcover (q : Piece H) (hq : q.val ∈ ball v.val r) : q.val ∈ U :=
    ⟨hq, mem_iInter.mp q.property (cuffIndex j)⟩
  obtain ⟨e, he⟩ := piece_window_chart H b v hs' hU hcover
  exact ⟨r, hr, e, he, hnot⟩

/-- In the interior of a cuff side a single hexagon supplies the pants
half-disk chart in that piece's original coordinates. -/
theorem cuff_piece_half_ball (H : RightAngledHexagon) (j : Fin 3) (b : Bool) (v : Piece H)
    (hv : v.val ∈ (H.line (cuffIndex j)).carrier)
    (hstrict : v.val ∈ strictOff H {cuffIndex j}) :
    ∃ r > 0, ∃ e : ball (pieceInclusion H b v) r ≃ᵢ ↥(ball v.val r ∩ (H.line (cuffIndex j)).halfPlane),
      ∀ q : Piece H, ∀ hq : pieceInclusion H b q ∈ ball (pieceInclusion H b v) r,
        (e ⟨pieceInclusion H b q, hq⟩).val = q.val := by
  obtain ⟨r, hr, e, he, _⟩ := cuff_piece_half_ball_one_side H j b v hv hstrict
  exact ⟨r, hr, e, he⟩

end Bolza.ThetaFamily.DoubleAtlasCuffPiece
