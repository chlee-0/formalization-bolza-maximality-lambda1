/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYFiniteReplay.NativeRayleigh
import Bolza.KYFiniteReplay.Order22Data
import Bolza.KYFiniteReplay.RootCoverAdmissible
import Bolza.KYFiniteReplay.ScalarAssembly
import Bolza.PaperSkeleton.IntegratedChart.LengthFiniteEnergy

noncomputable section
set_option autoImplicit false

namespace Bolza.KYFiniteReplay.Order22PhysicalComparison

open Basic (Problem Decision)
open Analytic (AnalyticInputs BlockEnclosure)
open PaperSkeleton.Theta (ThetaFamily)
open PaperSkeleton.RationalBoxes (Box)
open PaperSkeleton.KYGlobal.ShortestMatching
open PaperSkeleton.IntegratedChart.LengthMap (lengthEnergy)
open PaperSkeleton.WPLeaf (bolzaRatio)
open ThetaFamily.Symmetry.ClosedDoubleFamily (closedDoubleFamily)

def problem : Problem where
  admissible := Admissible
  ordered := fun _ hp => hp.1
  lengthEnergy := fun p => lengthEnergy p.lengths.val
  trialDeficit := NativeRayleigh.deficit
  bolzaRatio := bolzaRatio

def tests : TestFunctions := ⟨problem.lengthEnergy, problem.trialDeficit⟩

/-- The order-22 replay uses the proved scalar bounds for the native Bolza ratio. -/
theorem analyticInputs
    (blocks : ∀ (i : Nat) (B : Analytic.Block), Order22Data.data.blocks[i]? = some B → BlockEnclosure problem B) :
    AnalyticInputs problem Order22Data.data :=
  ⟨blocks, ScalarAssembly.scalarEnclosure problem rfl⟩

/-- Assemble finite comparison on the native closed double from all checked
visits and the physical enclosures of the stored order-22 blocks. -/
theorem finiteComparison {T : ThetaFamily} (hT : T.surface = closedDoubleFamily)
    (blocks : ∀ (i : Nat) (B : Analytic.Block), Order22Data.data.blocks[i]? = some B → BlockEnclosure problem B)
    {visits : List Replay.Visit} {leaves : List Box}
    (replay : Replay.Checked problem Order22Data.data RootCover.roots visits leaves) :
    FiniteComparison T tests := by
  refine ⟨?_, NativeRayleigh.rayleigh hT problem.lengthEnergy⟩
  have h := Replay.finite_comparison_boxes_of_replay
    (analyticInputs blocks) replay RootCover.rootCover
  simpa only [Decision, problem, tests, Basic.Problem.distortion, distortionTest,
    PaperSkeleton.WPLeaf.bolzaRatio, PaperSkeleton.WPLeaf.bolzaLength,
    WPNativeBolzaEvaluation.systole, Basic.trialNormSq] using h

end Bolza.KYFiniteReplay.Order22PhysicalComparison

#print axioms Bolza.KYFiniteReplay.Order22PhysicalComparison.analyticInputs
#print axioms Bolza.KYFiniteReplay.Order22PhysicalComparison.finiteComparison
