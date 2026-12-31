/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYFiniteReplay.Order22LengthCertificates
import Bolza.KYFiniteReplay.Order22TrialSlot

/-! Join the verified length and trial coefficient certificates using one
ordered rule. The evaluated physical trial rule remains the per-slot input. -/

set_option autoImplicit false

namespace Bolza.KYFiniteReplay.Order22BlockCertificates

open Analytic (Block BlockEnclosure)
open KYBall.KYNativeZQuadrature (Rule)
open PaperSkeleton.IntegratedChart.LengthTaylor (Fit)
open PaperSkeleton.IntegratedChart.LengthTaylor.Certificate (leg)
open Order22PhysicalComparison (problem)
open Order22TrialSlot (EvaluatedRule)

theorem block_enclosures (Q : Rule 23)
    (hFit : List.Forall₂ (fun t i => Fit t (Q.nodes i) (Q.weights i)) leg
      (List.ofFn fun i : Fin 23 => i))
    (rules : ∀ i, EvaluatedRule i Q) :
    ∀ (i : Nat) (B : Block), Order22Data.data.blocks[i]? = some B → BlockEnclosure problem B :=
  Order22BlockInputs.blockEnclosures Q
    (fun _ _ hB =>
      Order22LengthInputs.lengthBounds Q hFit Order22LengthCertificates.taylor_bounds hB)
    (fun _ _ hB => Order22TrialSlot.trial_bounds Q rules hB)

end Bolza.KYFiniteReplay.Order22BlockCertificates

#print axioms Bolza.KYFiniteReplay.Order22BlockCertificates.block_enclosures
