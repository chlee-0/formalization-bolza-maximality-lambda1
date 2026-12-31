/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.ThetaFamily.Dumbbell.RealizeMarkedCuts
import Bolza.ThetaFamily.Dumbbell.RealizeCoverage
import Bolza.PaperSkeleton.MetricPants.ActualSideGluingEdges

noncomputable section
set_option autoImplicit false

namespace Bolza.ThetaFamily.Dumbbell.RealizePieceProjection

open scoped UpperHalfPlane
open PaperSkeleton.Model PaperSkeleton.Theta
open PaperSkeleton.MetricPants.ActualCutInputs
open PaperSkeleton.MetricPants.ActualSideGluingMotion (pieceMotion)
open PaperSkeleton.MetricPants.CutSideHomeomorph (forgetCut)
open PaperSkeleton.MetricPants.LiftedSides (piece)
open HyperbolicPants.Gluing
open ThetaFamily.DoubleAtlasBall (pieceInclusion)
open ThetaFamily.Symmetry.PantsCongruence (sheet)
open ThetaFamily.Dumbbell.Cuffs
open ThetaFamily.Dumbbell.RealizeMarkedCuts ThetaFamily.Dumbbell.RealizeCutPants
open ThetaFamily.Dumbbell.RealizeCoverage

variable {X : GenusTwo} {l : Lengths} {D : PantsDecomposition X l}

private theorem forget_cut_piece {k : Bool} {I : CutInputs D k} (P : CutPants I)
    (c : Bool) (p : Piece P.G₀.hexagon) :
    forgetCut X.val (piece X.val (D.side k) I.z) (P.equiv (pieceInclusion P.G₀.hexagon c p)) =
      X.val.projection ((if c then P.motion.symm else 1) p.val) := by
  let forget := forgetCut X.val (piece X.val (D.side k) I.z)
  let H := P.G₀.hexagon
  let T := pieceMotion P.G₁.hexagon H P.motion P.vertices
  cases c
  · change forget (P.equiv (left H p)) = X.val.projection p.val
    rw [P.on_left] <;> rfl
  · obtain ⟨q, rfl⟩ := T.surjective p
    change forget (P.equiv (right H (T q))) = X.val.projection (P.motion.symm (T q).val)
    have hval : (T q).val = P.motion q.val := rfl
    rw [P.on_right q, hval, IsometryEquiv.symm_apply_apply] <;> rfl

variable {B : Bool ≃ Bool} {I : ∀ b, CutInputs D (B b)} {r : Bool → Fin 3}
variable {P : ∀ b, CutPants (I b)} {flip : Bool → Bool}

/-- In either model hexagon the projection is the original native lift
composed with the marked motion for that hexagon. -/
theorem projectPants_piece
    (M : ∀ b, MarkedCut (k := b) (I b) (r b) (P b) (flip b))
    (b c : Bool) (q : Piece (hexagon l b)) :
    projectPants B I (fun b => (M b).equiv) ⟨b, pieceInclusion (hexagon l b) c q⟩ =
      X.val.projection ((if sheet (flip b) c then (P b).motion.symm else 1)
        ((M b).motion.symm q.val)) := by
  let e := sheet (flip b) c
  obtain ⟨p, rfl⟩ := (M b).pieceEquiv.surjective q
  have he : sheet (flip b) e = c := by
    dsimp only [e]
    cases flip b <;> simp [sheet]
  have h := (M b).pieces e p
  rw [he] at h
  unfold projectPants
  dsimp only
  rw [h, (M b).piece_val, IsometryEquiv.symm_apply_apply]
  exact forget_cut_piece (P b) e p

end Bolza.ThetaFamily.Dumbbell.RealizePieceProjection
