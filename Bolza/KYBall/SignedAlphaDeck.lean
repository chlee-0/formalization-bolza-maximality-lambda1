/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.SignedAlphaHolomorphic
import Bolza.NativeChamberSheetBudgets

/-! Deck descent for the unweighted signed cyclic α density in KY.
The actual reciprocal lift acts twice. The deck average fixes a single
pointwise representative of the same native almost-everywhere density. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Bolza.KYBall.SignedAlphaDeck

open GluedCurve MeasureTheory WPNativeBolzaEvaluation
open GeneratorTransport (Generator)

attribute [local instance] T3AxialBaseline.sourcePseudoMetric
  T3AxialBaseline.sourceCharts T3AxialBaseline.sourceManifold

variable {G : Geometry} {A : ThinPartAmbientL2.Cover G.group G.disjoint}

local notation "μ" => BolzaSpectralInput.nativeVolume G
local notation "D" => GlobalReciprocal.hyperelliptic

/-- A.e. invariance of the unweighted α density for the actual deck map.
Its reciprocal law is on the weak trial values in `(X,Y,Z)` order. -/
theorem density_deck_ae (n : ℝ) (f : Fin 3 → Reference.H1 G A)
    (hTrial : ∀ i, (fun p => Reference.value G A (f i) (Generator.reciprocal.homeomorph p)) =ᵐ[μ]
      fun p => (SignedAlphaHolomorphic.rotation .reciprocal).sign i *
        Reference.value G A (f (NativeTraceCovariance.axes .reciprocal i)) p) :
    (fun p => SignedAlphaCyclic.density n f (D p)) =ᵐ[μ] SignedAlphaCyclic.density n f := by
  have hStep := SignedAlphaHolomorphic.density_generator .reciprocal n f hTrial
  have hm : MeasurePreserving (Generator.reciprocal.homeomorph : Space → Space) μ μ :=
    T3NativeTrialLaws.generator_measurePreserving G .reciprocal
  change (fun p => SignedAlphaCyclic.density n f
    (Generator.reciprocal.homeomorph (Generator.reciprocal.homeomorph p))) =ᵐ[μ]
      SignedAlphaCyclic.density n f
  exact (hm.quasiMeasurePreserving.ae_eq_comp hStep).trans hStep

/-- The average of a density with its actual deck pullback. -/
def average (F : Space → ℝ) (p : Space) : ℝ := (F p + F (D p)) / 2

/-- The pointwise sheet law required by `first_sheet_signed_integral`. -/
theorem average_sheet (F : Space → ℝ) (p : Space) :
    average F (NativeChamberSheetBudgets.hyperellipticDiffeo p) = average F p := by
  rw [NativeChamberSheetBudgets.hyperellipticDiffeo_apply]
  have h : D (D p) = p := GlobalReciprocal.fourth p
  unfold average
  rw [h, add_comm]

/-- Averaging changes the original density only on a native null set. -/
theorem ae_eq_average (F : Space → ℝ) (hDeck : (fun p => F (D p)) =ᵐ[μ] F) :
    F =ᵐ[μ] average F := by
  filter_upwards [hDeck] with p hp
  change F p = (F p + F (D p)) / 2
  change F (D p) = F p at hp
  rw [hp]
  ring

end Bolza.KYBall.SignedAlphaDeck
