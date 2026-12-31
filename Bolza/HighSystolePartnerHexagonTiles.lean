/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThetaFamily.Dumbbell.RealizeCutPants

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.HighSystolePartnerHexagonTiles

open Set PaperSkeleton.Model PaperSkeleton.Theta
open HyperbolicPolygons.Hexagon HyperbolicPolygons.Area HyperbolicPants.Gluing
open PaperSkeleton.MetricPants.ActualCutInputs PaperSkeleton.MetricPants.ActualHexagons
open PaperSkeleton.MetricPants.ActualHexagonsClosure PaperSkeleton.MetricPants.ActualLiftedSeamChambers
open PaperSkeleton.MetricPants.CutPieceCover PaperSkeleton.MetricPants.LiftedSides
open PaperSkeleton.MetricPants.ActualSideGluingEdges PaperSkeleton.MetricPants.ActualSideGluingMotion
open PaperSkeleton.MetricPants.DeckSeamLocalFiniteness
open ThetaFamily.Dumbbell.RealizeCutPants
open scoped UpperHalfPlane

variable {X : GenusTwo} {l : Lengths} {D : PantsDecomposition X l}
variable {b : Bool} {I : CutInputs D b}

def toPants (P : CutPants I) (u : ClosedPiece D b I.z) : Pants P.G₀.hexagon :=
  P.equiv.symm (cutProject X.val (piece X.val (D.side b) I.z) u)

def tile (P : CutPants I) : Bool × PieceStabilizer D b I.z → Set ℍ :=
  translateFamily X.val (stabilizer X.val (piece X.val (D.side b) I.z))
    (fun d => if d then region P.G₁.hexagon else region P.G₀.hexagon)

private theorem regionAt_compact (P : CutPants I) (d : Bool) :
    IsCompact (if d then region P.G₁.hexagon else region P.G₀.hexagon) := by
  cases d <;> exact HyperbolicPants.Topology.region_compact _

theorem tile_closed (P : CutPants I) (j : Bool × PieceStabilizer D b I.z) :
    IsClosed (tile P j) := by
  unfold tile translateFamily
  exact ((regionAt_compact P j.1).image (j.2.val : ℍ ≃ᵢ ℍ).continuous).isClosed

theorem tiles_locallyFinite (P : CutPants I) : LocallyFinite (tile P) := by
  unfold tile
  exact deck_seams_locallyFinite X.val _ _ (regionAt_compact P)

private theorem project_eq_of_motion (D : PantsDecomposition X l) (b : Bool) (z : ℍ)
    (p u : ClosedPiece D b z) (k : PieceStabilizer D b z)
    (hk : (k.val : ℍ ≃ᵢ ℍ) p.val = u.val) :
    project D b z u = project D b z p :=
  ((cutProject_eq_iff X.val (piece X.val (D.side b) z) p u).mpr ⟨k, hk⟩).symm

private theorem toPants_left_of_motion (P : CutPants I) (p : Piece P.G₀.hexagon)
    (u : ClosedPiece D b I.z) (k : PieceStabilizer D b I.z)
    (hk : (k.val : ℍ ≃ᵢ ℍ) p.val = u.val) :
    toPants P u = left P.G₀.hexagon p := by
  have he : project D b I.z u = cutMap P.u₀.val P.G₀ p :=
    project_eq_of_motion D b I.z (closedPoint P.u₀.val P.G₀ p) u k hk
  change P.equiv.symm (project D b I.z u) = _
  rw [he, ← P.on_left p, P.equiv.symm_apply_apply]

private theorem toPants_right_of_motion (P : CutPants I) (p : Piece P.G₁.hexagon)
    (u : ClosedPiece D b I.z) (k : PieceStabilizer D b I.z)
    (hk : (k.val : ℍ ≃ᵢ ℍ) p.val = u.val) :
    toPants P u = right P.G₀.hexagon
      (pieceMotion P.G₁.hexagon P.G₀.hexagon P.motion P.vertices p) := by
  have he : project D b I.z u = cutMap P.u₁.val P.G₁ p :=
    project_eq_of_motion D b I.z (closedPoint P.u₁.val P.G₁ p) u k hk
  change P.equiv.symm (project D b I.z u) = _
  rw [he, ← P.on_right p, P.equiv.symm_apply_apply]

theorem exists_tile (P : CutPants I) (u : ClosedPiece D b I.z) :
    ∃ j, u.val ∈ tile P j := by
  have hu : toPants P u ∈ range (left P.G₀.hexagon) ∪ range (right P.G₀.hexagon) := by
    rw [range_left_union_right]
    trivial
  have hproj : P.equiv (toPants P u) = project D b I.z u :=
    P.equiv.apply_symm_apply _
  rcases hu with ⟨p, hp⟩ | ⟨p, hp⟩
  · have he : cutMap P.u₀.val P.G₀ p = project D b I.z u :=
      (P.on_left p).symm.trans ((congrArg P.equiv hp).trans hproj)
    obtain ⟨k, hk⟩ := (cutProject_eq_iff X.val _ (closedPoint P.u₀.val P.G₀ p) u).mp he
    exact ⟨(false, k), p.val, p.property, hk⟩
  · obtain ⟨q, rfl⟩ := (pieceMotion P.G₁.hexagon P.G₀.hexagon P.motion P.vertices).surjective p
    have he : cutMap P.u₁.val P.G₁ q = project D b I.z u :=
      (P.on_right q).symm.trans ((congrArg P.equiv hp).trans hproj)
    obtain ⟨k, hk⟩ := (cutProject_eq_iff X.val _ (closedPoint P.u₁.val P.G₁ q) u).mp he
    exact ⟨(true, k), q.val, q.property, hk⟩

/-- On a common translated hexagon the map to the sewn pants preserves
distances. The deck motion changes neither the projection nor the length. -/
theorem tile_dist (P : CutPants I) (j : Bool × PieceStabilizer D b I.z)
    (u v : ClosedPiece D b I.z) (hu : u.val ∈ tile P j) (hv : v.val ∈ tile P j) :
    dist (toPants P u) (toPants P v) = dist u.val v.val := by
  obtain ⟨d, k⟩ := j
  obtain ⟨x, hx, hxu⟩ := hu
  obtain ⟨y, hy, hyv⟩ := hv
  have hd : dist x y = dist u.val v.val := by
    rw [← hxu, ← hyv]
    exact ((k.val : ℍ ≃ᵢ ℍ).dist_eq x y).symm
  cases d
  · let p : Piece P.G₀.hexagon := ⟨x, hx⟩
    let q : Piece P.G₀.hexagon := ⟨y, hy⟩
    rw [toPants_left_of_motion P p u k hxu, toPants_left_of_motion P q v k hyv,
      (left_isometry _).dist_eq]
    exact hd
  · let p : Piece P.G₁.hexagon := ⟨x, hx⟩
    let q : Piece P.G₁.hexagon := ⟨y, hy⟩
    rw [toPants_right_of_motion P p u k hxu, toPants_right_of_motion P q v k hyv,
      (right_isometry _).dist_eq]
    change dist (P.motion x) (P.motion y) = _
    exact (P.motion.dist_eq _ _).trans hd

end Bolza.HighSystolePartnerHexagonTiles
