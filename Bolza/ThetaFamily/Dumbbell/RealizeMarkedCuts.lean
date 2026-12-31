/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThetaFamily.Dumbbell.RealizeSides
public import Bolza.ThetaFamily.Dumbbell.RealizeModelBoundary

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.ThetaFamily.Dumbbell.RealizeMarkedCuts

open scoped UpperHalfPlane
open Set PaperSkeleton.Model PaperSkeleton.Theta
open PaperSkeleton.BersDraft.Incidence (Mixed)
open PaperSkeleton.MetricPants.ActualCollars
open PaperSkeleton.MetricPants.ActualCutInputs
open PaperSkeleton.MetricPants.CutArcLift
open PaperSkeleton.MetricPants.SeamComplementCover (BaseCut)
open HyperbolicPolygons.Hexagon HyperbolicPants.Gluing
open ThetaFamily.CuffCircle
open ThetaFamily.DoubleAtlasBall (pieceInclusion)
open ThetaFamily.Dumbbell.Cuffs ThetaFamily.Dumbbell.RealizeCutPants
open ThetaFamily.Dumbbell.RealizeSides ThetaFamily.Dumbbell.RealizeModelBoundary
open ThetaFamily.Symmetry.HexagonRelabel
open ThetaFamily.Symmetry.PantsCongruence (sheet)

variable {X : GenusTwo} {l : Lengths} {D : PantsDecomposition X l}

/-- The sign of the angular velocity of a marked cuff arc. -/
def angularSign (e : Bool) : ℝ := if e then -1 else 1

/-- A marked model cut with its two closed-piece formulas and chosen first sheet. -/
structure MarkedCut {b k : Bool} (I : CutInputs D b) (a : Fin 3)
    (P : CutPants I) (flip : Bool) where
  pieceEquiv : Piece P.G₀.hexagon ≃ᵢ Piece (hexagon l k)
  equiv : Pants (hexagon l k) ≃ₜ BaseCut D b I.z
  motion : ℍ ≃ᵢ ℍ
  piece_val : ∀ p, (pieceEquiv p).val = motion p.val
  vertices : ∀ j, motion (P.G₀.hexagon.vertex (vertexIndex a false j)) = (hexagon l k).vertex j
  faces : ∀ j z, motion z ∈ (hexagon l k).side j ↔ z ∈ P.G₀.hexagon.side (sideIndex a false j)
  pieces : ∀ c p, equiv (pieceInclusion (hexagon l k) (sheet flip c) (pieceEquiv p)) =
    P.equiv (pieceInclusion P.G₀.hexagon c p)

theorem exists_markedCuts (A : Collars D) (hm : ∀ i, Mixed A i ↔ i = 0) :
    ∃ (B : Bool ≃ Bool) (I : ∀ b, CutInputs D (B b)) (r : Bool → Fin 3)
      (P : ∀ b, CutPants (I b)),
      (∀ b, (I b).A = A) ∧
      (∀ b j, ((I b).q (cuffLabel (r b) false j)).val.1 = pantsLengthIndex b j) ∧
      (∀ b flip, Nonempty (MarkedCut (k := b) (I b) (r b) (P b) flip)) := by
  classical
  obtain ⟨B, hB⟩ := ordered_model_cuts A hm
  choose I r P hA hl hmodel using hB
  refine ⟨B, I, r, P, hA, hl, fun b flip => ?_⟩
  obtain ⟨E, F, m, hE, hv, hf, hp⟩ := hmodel b flip
  exact ⟨⟨E, F, m, hE, hv, hf, hp⟩⟩

theorem marked_cuff_image {b k flip : Bool} {I : CutInputs D b} {r : Fin 3}
    {P : CutPants I} (M : MarkedCut (k := k) I r P flip) (j : Fin 3) :
    M.equiv '' range (cuffParam (hexagon l k) j) =
      signedBoundary I.hz (I.q (cuffLabel r false j)) := by
  refine model_cuff_image P k flip r M.pieceEquiv M.equiv (fun j p => ?_) M.pieces j
  rw [M.piece_val, M.faces, sideIndex_cuff]

end Bolza.ThetaFamily.Dumbbell.RealizeMarkedCuts
