/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYFiniteReplay.Order22BlockCertificates
import Bolza.KYFiniteReplay.Order22CompleteReplay
import Bolza.KYFiniteReplay.Order22TrialBlock222Fitted
import Bolza.KYFiniteReplay.Order22TrialBlock122Fitted
import Bolza.KYFiniteReplay.Order22TrialBlock112Fitted
import Bolza.KYFiniteReplay.Order22TrialBlock111Fitted
import Bolza.KYFiniteReplay.Order22TrialBlock012Fitted
import Bolza.KYFiniteReplay.Order22TrialBlock113Fitted
import Bolza.KYFiniteReplay.Order22TrialBlock011Fitted
import Bolza.KYFiniteReplay.Order22TrialBlock002Fitted
import Bolza.KYFiniteReplay.Order22TrialBlock013Fitted
import Bolza.KYFiniteReplay.Order22TrialBlock114Fitted
import Bolza.KYFiniteReplay.Order22TrialBlock001Fitted
import Bolza.KYFiniteReplay.Order22TrialBlock003Fitted
import Bolza.KYFiniteReplay.Order22TrialBlock014Fitted
import Bolza.KYFiniteReplay.Order22TrialBlock000Fitted
import Bolza.KYFiniteReplay.Order22TrialBlock004Fitted
import Bolza.KYFiniteReplay.Order22TrialBlock005Fitted

/-! Use the fitted trial bound at every retained replay slot. The finite
comparison is for the physical closed-double family. -/

set_option autoImplicit false

namespace Bolza.KYFiniteReplay.Order22FittedTrialReplay

open KYBall.KYNativeZQuadrature (Rule)
open PaperSkeleton.Theta (ThetaFamily)
open PaperSkeleton.KYGlobal.ShortestMatching (FiniteComparison)
open PaperSkeleton.IntegratedChart.LengthTaylor (Fit)
open PaperSkeleton.IntegratedChart.LengthTaylor.Certificate (leg)
open ThetaFamily.Symmetry.ClosedDoubleFamily (closedDoubleFamily)
open Order22PhysicalComparison (tests)
open Order22TrialCoefficientData (Slot)
open Order22TrialSlot (EvaluatedRule)

set_option maxHeartbeats 4000000 in
/-- All retained blocks use the same fitted rule and its node order. -/
theorem evaluated_rules (Q : Rule 23)
    (hFit : List.Forall₂ (fun t i => Fit t (Q.nodes i) (Q.weights i)) leg
      (List.ofFn fun i : Fin 23 => i)) (i : Slot) : EvaluatedRule i Q := by
  change Fin 16 at i
  fin_cases i
  · exact Order22TrialBlock222Fitted.evaluated_rule Q hFit
  · exact Order22TrialBlock122Fitted.evaluated_rule Q hFit
  · exact Order22TrialBlock112Fitted.evaluated_rule Q hFit
  · exact Order22TrialBlock111Fitted.evaluated_rule Q hFit
  · exact Order22TrialBlock012Fitted.evaluated_rule Q hFit
  · exact Order22TrialBlock113Fitted.evaluated_rule Q hFit
  · exact Order22TrialBlock011Fitted.evaluated_rule Q hFit
  · exact Order22TrialBlock002Fitted.evaluated_rule Q hFit
  · exact Order22TrialBlock013Fitted.evaluated_rule Q hFit
  · exact Order22TrialBlock114Fitted.evaluated_rule Q hFit
  · exact Order22TrialBlock001Fitted.evaluated_rule Q hFit
  · exact Order22TrialBlock003Fitted.evaluated_rule Q hFit
  · exact Order22TrialBlock014Fitted.evaluated_rule Q hFit
  · exact Order22TrialBlock000Fitted.evaluated_rule Q hFit
  · exact Order22TrialBlock004Fitted.evaluated_rule Q hFit
  · exact Order22TrialBlock005Fitted.evaluated_rule Q hFit

/-- Obtain the native finite comparison using the fitted Gauss rule. -/
theorem finiteComparison_of_gauss {T : ThetaFamily}
    (hT : T.surface = closedDoubleFamily) : FiniteComparison T tests := by
  obtain ⟨σ, hFit⟩ := Order22LengthInputs.exists_fitted_rule
  exact Order22CompleteReplay.finiteComparison hT
    (Order22BlockCertificates.block_enclosures _ hFit (evaluated_rules _ hFit))

end Bolza.KYFiniteReplay.Order22FittedTrialReplay

#print axioms Bolza.KYFiniteReplay.Order22FittedTrialReplay.evaluated_rules
#print axioms Bolza.KYFiniteReplay.Order22FittedTrialReplay.finiteComparison_of_gauss
