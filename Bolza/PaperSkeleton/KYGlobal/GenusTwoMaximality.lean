/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.IntegratedChart.AC0070PhysicalDistortionCriterion
import Bolza.PaperSkeleton.IntegratedChart.AC0070MarkedChartCore
import Bolza.PaperSkeleton.KYGlobal.AC0070PhysicalFamilyAssembly
import Bolza.PaperSkeleton.KYGlobal.OctagonPositiveBallInputs
import Bolza.PaperSkeleton.ShortestMatching.CompactFromMarkedFolds
import Bolza.KYFiniteReplay.Order22FittedTrialReplay

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.KYGlobal.GenusTwoMaximality

open Model Reference HarmonicModel Theta
open MarkedWitness (witness)
open KYFiniteReplay
open KYFiniteReplay.Order22PhysicalComparison (problem tests analyticInputs)
open IntegratedChart.AC0070MarkedChartCore (exists_coverMarking_of_lift)
open IntegratedChart.AC0070PhysicalDistortionCriterion (distortionCriterion)
open PaperSkeleton.ShortestMatching.CompactFromMarkedFolds (exists_admissible_closed_double)

private theorem finiteComparison : AC0070PhysicalFamily.FiniteComparison tests := by
  obtain ⟨σ, hFit⟩ := Order22LengthInputs.exists_fitted_rule
  have blocks := Order22BlockCertificates.block_enclosures _ hFit
    (Order22FittedTrialReplay.evaluated_rules _ hFit)
  refine ⟨?_, fun p _ hlevel z => NativeRayleigh.native_nonneg p hlevel z⟩
  have h := Replay.finite_comparison_boxes_of_replay
    (analyticInputs blocks) (Order22CompleteReplay.checked problem (fun _ h => h)) RootCover.rootCover
  simpa only [Basic.Decision, problem, tests, Basic.Problem.distortion, ShortestMatching.distortionTest,
    WPLeaf.bolzaRatio, WPLeaf.bolzaLength, WPNativeBolzaEvaluation.systole, Basic.trialNormSq] using h

private theorem chartReduction :
    AC0070PhysicalFamily.ChartReduction witness NativeTops.chart tests := by
  intro p hp ht
  obtain ⟨o, U, k, hU, hLip, hPos, hk₀, hk₁, hBound, hEnergy⟩ := distortionCriterion p hp ht
  obtain ⟨F, V, hF, _, hMark⟩ := exists_coverMarking_of_lift o hU hLip hPos hk₀ hk₁ hBound hEnergy
  exact ⟨F, oriented_to_isometric (NativeTops.member_of_marking
    (hF.le.trans (by norm_num : (0.30 : ℝ) ≤ 3 / 10)) hMark),
    hF.trans_le (by norm_num : (0.30 : ℝ) ≤ 3 / 10)⟩

/-- The first positive eigenvalue of a closed hyperbolic genus-two
surface is at most the actual Bolza eigenvalue. Equality is equivalent
to an isometry with the marked Bolza surface. -/
theorem maximality :
    ∀ Y : GenusTwo, lambda1 Y.val ≤ lambda1 (surface witness) ∧
      (lambda1 Y.val = lambda1 (surface witness) ↔ Isometric Y.val (surface witness)) := by
  have hChart := AC0070PhysicalFamilyAssembly.globalChart_of_parts
    exists_admissible_closed_double finiteComparison chartReduction
  refine ShortestMatching.theta_of_globalChart witness NativeTops.chart hChart
    (NativeTops.ball30 OctagonPositiveBallInputs.inputs) ?_
  rw [NativeTops.member_zero]
  exact oriented_to_isometric (Local.member_of_same_moduli_point (X := NativeTops.bolzaPoint) rfl)

end Bolza.PaperSkeleton.KYGlobal.GenusTwoMaximality

set_option pp.fullNames true in
#print axioms Bolza.PaperSkeleton.KYGlobal.GenusTwoMaximality.maximality
