/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThetaFamily.Symmetry.MarkedArclength
import Bolza.PaperSkeleton.MetricPants.ActualSideGluingMotion
import Bolza.HyperbolicPolygons.Uniqueness

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientThetaSideCongruence

open scoped UpperHalfPlane
open HyperbolicPolygons.Hexagon HyperbolicPolygons.Uniqueness
open HyperbolicPants.Gluing HyperbolicPants.CuffPath
open PaperSkeleton.MetricPants.ActualSideGluingMotion (mem_region_transport mem_side_transport)
open ThetaFamily.CuffCircle
open ThetaFamily.DoubleAtlasBall (pieceInclusion)
open ThetaFamily.Symmetry.PantsCongruence ThetaFamily.Symmetry.HexagonRelabel
open ThetaFamily.Symmetry.HalfTransport ThetaFamily.Symmetry.MarkedArclength

/-- A congruence of the two closed pants models with the prescribed cuff
labels and the same signed arclength velocity at every cuff. -/
structure MarkedCongruence (H K : RightAngledHexagon) (σ : Equiv.Perm (Fin 3)) (s : ℝ) where
  motion : ℍ ≃ᵢ ℍ
  piece : Piece H ≃ᵢ Piece K
  pants : Pants H ≃ᵢ Pants K
  flip : Bool
  offset : Fin 3 → ℝ
  piece_val : ∀ p, (piece p).val = motion p.val
  piece_image : ∀ c p, pants (pieceInclusion H c p) = pieceInclusion K (sheet flip c) (piece p)
  cuff_map : ∀ (j : Fin 3) (u : ℝ),
    pants (cuffParam H (σ j) (u : AddCircle (period H (σ j)))) =
      cuffParam K j ((offset j + s * u : ℝ) : AddCircle (period K j))

private theorem initial_foot {H K : RightAngledHexagon} (σ : Equiv.Perm (Fin 3))
    (a : Fin 3) (rev : Bool) (f : ℍ ≃ᵢ ℍ)
    (hRegion : ∀ z, f z ∈ HyperbolicPolygons.Area.region K ↔ z ∈ HyperbolicPolygons.Area.region H)
    (hLabel : ∀ i, cuffLabel a rev i = σ i)
    (hVertex : ∀ j, f (H.vertex (vertexIndex a rev j)) = K.vertex j) (i : Fin 3) :
    restrictPiece f hRegion (start H (σ i)) = if rev then finish K i else start K i := by
  have he := hVertex (if rev then cuffIndex i + 1 else cuffIndex i)
  rw [initial_vertexIndex, sideIndex_cuff, hLabel] at he
  apply Subtype.ext
  cases rev
  · exact he
  · exact he

/-- Right-angled-hexagon uniqueness with the actual three cuff labels.
The choice of sheet fixes the prescribed arclength sign. -/
theorem exists_markedCongruence (H K : RightAngledHexagon) (σ : Equiv.Perm (Fin 3))
    (s : ℝ) (hs : s = 1 ∨ s = -1)
    (hlen : ∀ i, H.length (cuffIndex (σ i)) = K.length (cuffIndex i)) :
    Nonempty (MarkedCongruence H K σ s) := by
  obtain ⟨a, rev, hlabel⟩ := exists_cuffLabel σ
  let J := relabel H a rev
  have hJ (i : Fin 3) : J.length (cuffIndex i) = K.length (cuffIndex i) := by
    change (relabel H a rev).length (cuffIndex i) = _
    rw [relabel_length, sideIndex_cuff, hlabel]
    exact hlen i
  obtain ⟨m, hm⟩ := hexagon_unique J K (hJ 0) (hJ 1) (hJ 2)
  have hv (j : Fin 6) : m (H.vertex (vertexIndex a rev j)) = K.vertex j := by
    rw [← relabel_vertex]
    exact hm j
  have hr (z : ℍ) : m z ∈ HyperbolicPolygons.Area.region K ↔
      z ∈ HyperbolicPolygons.Area.region H :=
    (mem_region_transport J K m hm z).trans (mem_relabel_region H a rev z)
  have hf (j : Fin 6) (z : ℍ) : m z ∈ K.side j ↔ z ∈ H.side (sideIndex a rev j) :=
    (mem_side_transport J K m hm j z).trans (mem_relabel_side H a rev j z)
  let E := restrictPiece m hr
  have hS := map_seamSet E a rev (fun j p => hf j p.val)
  obtain ⟨flip, hflip⟩ := exists_sheet_sign rev s hs
  let F := liftPiece E hS flip
  have hF := liftPiece_incl E hS flip
  refine ⟨⟨m, E, F, flip, fun i => footOffset rev (K.length (cuffIndex i)),
    restrictPiece_val m hr, hF, ?_⟩⟩
  intro i u
  have hside (p : Piece H) (hp : p.val ∈ H.side (cuffIndex (σ i))) :
      (E p).val ∈ K.side (cuffIndex i) := by
    have hh := hf (cuffIndex i) p.val
    rw [sideIndex_cuff, hlabel] at hh
    exact hh.mpr hp
  have hh := map_half (σ i) i rev E (hlen i) hside (initial_foot σ a rev m hr hlabel hv i)
  simpa only [hflip] using map_cuffParam_coe (σ i) i rev flip E F hF hh (hlen i) u

end Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientThetaSideCongruence
