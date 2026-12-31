/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.ThetaFamily.Dumbbell.RealizeChartGerm
import Bolza.ThetaFamily.Dumbbell.RealizePieceProjection

noncomputable section
set_option autoImplicit false

namespace Bolza.ThetaFamily.Dumbbell.RealizePieceLifts

open scoped UpperHalfPlane
open PaperSkeleton.Model PaperSkeleton.Theta
open PaperSkeleton.MetricPants.ActualCutInputs
open ThetaFamily.DoubleAtlasBall (pieceInclusion)
open ThetaFamily.Symmetry.PantsCongruence (sheet)
open ThetaFamily.Dumbbell.Cuffs ThetaFamily.Dumbbell.Quotient
open ThetaFamily.Dumbbell.RealizeMarkedCuts ThetaFamily.Dumbbell.RealizeCutPants
open ThetaFamily.Dumbbell.RealizeCoverage ThetaFamily.Dumbbell.RealizeCharts
open ThetaFamily.Dumbbell.RealizeChartGerm ThetaFamily.Dumbbell.RealizePieceProjection

variable {X : GenusTwo} {l : Lengths} {D : PantsDecomposition X l}
variable {B : Bool ≃ Bool} {I : ∀ b, CutInputs D (B b)} {r : Bool → Fin 3}
variable {P : ∀ b, CutPants (I b)} {flip : Bool → Bool}

/-- The descended map has the native chart germ at every point, using the
actual deck lifts of the marked hexagons together with both DB1 branches. -/
theorem projectionChartIsometric_of_markedCuts
    (M : ∀ b, MarkedCut (k := b) (I b) (r b) (P b) (flip b))
    {t : Triple} (E : Dumbbell l t ≃ₜ X.val.carrier)
    (hE : ∀ x, E (proj l t x) = projectPants B I (fun b => (M b).equiv) x) :
    ProjectionChartIsometric X.val E.symm := by
  refine projectionChartIsometric_of_pieces X.val E
    (fun b c => (if sheet (flip b) c then (P b).motion.symm else 1) * (M b).motion.symm)
    (fun b c q => ?_)
  exact (hE ⟨b, pieceInclusion (hexagon l b) c q⟩).trans (projectPants_piece M b c q)

end Bolza.ThetaFamily.Dumbbell.RealizePieceLifts
