/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThetaFamily.DoubleAtlasBall
import Bolza.HyperbolicPants.Topology

@[expose] public section
noncomputable section

namespace Bolza.ThetaFamily.DoubleAtlasPieceWindow

open scoped UpperHalfPlane
open Set Metric
open HyperbolicPolygons.Hexagon
open HyperbolicPolygons.Area (region)
open HyperbolicPants.Gluing
open ThetaFamily.DoubleAtlasBall

private theorem not_in_opposite (H : RightAngledHexagon) (b : Bool) (p q : Piece H)
    (hp : p ∉ seamSet H) :
    pieceInclusion H b p ≠ pieceInclusion H (!b) q := by
  intro h
  apply hp
  cases b
  · exact ((left_eq_right_iff H p q).mp h).2
  · have he := (left_eq_right_iff H q p).mp h.symm
    exact he.1 ▸ he.2

/-- At a point outside the seams, a small pants ball avoids the entire
opposite piece. -/
theorem piece_ball_avoids_other (H : RightAngledHexagon) (b : Bool) (p : Piece H)
    (hp : p ∉ seamSet H) :
    ∃ s > 0, ∀ q : Piece H, pieceInclusion H (!b) q ∉ ball (pieceInclusion H b p) s := by
  have hclosed : IsClosed (range (pieceInclusion H (!b))) :=
    ((pieceInclusion_isometry H (!b)).continuous.isClosedEmbedding
      (pieceInclusion_isometry H (!b)).injective).isClosed_range
  have hp' : pieceInclusion H b p ∈ (range (pieceInclusion H (!b)))ᶜ := by
    rintro ⟨q, he⟩
    exact not_in_opposite H b p q hp he.symm
  obtain ⟨s, hs, hb⟩ := Metric.isOpen_iff.mp hclosed.isOpen_compl _ hp'
  exact ⟨s, hs, fun q hq => hb hq (mem_range_self q)⟩

/-- At a point outside the seams, a small pants ball lies in the same piece. -/
theorem piece_ball_single (H : RightAngledHexagon) (b : Bool) (p : Piece H)
    (hp : p ∉ seamSet H) :
    ∃ s > 0, ball (pieceInclusion H b p) s ⊆ range (pieceInclusion H b) := by
  have hclosed : IsClosed (range (pieceInclusion H (!b))) :=
    ((pieceInclusion_isometry H (!b)).continuous.isClosedEmbedding
      (pieceInclusion_isometry H (!b)).injective).isClosed_range
  have hp' : pieceInclusion H b p ∈ (range (pieceInclusion H (!b)))ᶜ := by
    rintro ⟨q, he⟩
    exact not_in_opposite H b p q hp he.symm
  obtain ⟨s, hs, hball⟩ := Metric.isOpen_iff.mp hclosed.isOpen_compl _ hp'
  refine ⟨s, hs, fun x hx => ?_⟩
  have he : x ∈ range (left H) ∪ range (right H) := by
    rw [range_left_union_right]
    exact mem_univ _
  cases b
  · exact he.resolve_right (hball hx)
  · exact he.resolve_left (hball hx)

/-- On a ball contained in a single piece, any ambient section with the
same points gives the chart by the stored piece isometry. -/
theorem piece_window_chart (H : RightAngledHexagon) (b : Bool) (p : Piece H)
    {r : ℝ} {U : Set ℍ}
    (hball : ball (pieceInclusion H b p) r ⊆ range (pieceInclusion H b))
    (hu : U ⊆ ball p.val r ∩ region H)
    (hcover : ∀ q : Piece H, q.val ∈ ball p.val r → q.val ∈ U) :
    ∃ e : ball (pieceInclusion H b p) r ≃ᵢ U,
      ∀ q : Piece H, ∀ hq : pieceInclusion H b q ∈ ball (pieceInclusion H b p) r,
        (e ⟨pieceInclusion H b q, hq⟩).val = q.val := by
  let f (z : U) : Pants H := pieceInclusion H b ⟨z.val, (hu z.property).2⟩
  have hf : Isometry f := Isometry.of_dist_eq fun x y =>
    pieceInclusion_dist H b ⟨x.val, (hu x.property).2⟩ ⟨y.val, (hu y.property).2⟩
  have hnear (q : Piece H) (hq : pieceInclusion H b q ∈ ball (pieceInclusion H b p) r) :
      q.val ∈ ball p.val r := by
    change dist (pieceInclusion H b q) (pieceInclusion H b p) < r at hq
    rw [pieceInclusion_dist H b q p] at hq
    exact hq
  have hrange : range f = ball (pieceInclusion H b p) r := by
    ext x
    constructor
    · rintro ⟨z, rfl⟩
      change dist (pieceInclusion H b ⟨z.val, (hu z.property).2⟩) (pieceInclusion H b p) < r
      rw [pieceInclusion_dist]
      exact (hu z.property).1
    · intro hx
      obtain ⟨q, rfl⟩ := hball hx
      exact ⟨⟨q.val, hcover q (hnear q hx)⟩, rfl⟩
  let e := isometryOfRange f hf hrange
  refine ⟨e.symm, fun q hq => ?_⟩
  let z : U := ⟨q.val, hcover q (hnear q hq)⟩
  have he : e z = ⟨pieceInclusion H b q, hq⟩ := rfl
  rw [← he, e.symm_apply_apply]

end Bolza.ThetaFamily.DoubleAtlasPieceWindow
