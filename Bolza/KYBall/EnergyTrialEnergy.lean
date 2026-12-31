/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.EnergyFrame
import Bolza.KYBall.EnergyIntegral

noncomputable section

namespace Bolza.KYBall.EnergyTrialEnergy

open MeasureTheory GluedCurve WPNativeBolzaEvaluation EnergyIntegral
open scoped BigOperators

/-- Contract the entry readout after transporting the trial gradients almost everywhere. -/
private theorem pairing_eq {Ω V : Type*} [MeasurableSpace Ω]
    (vol : Measure Ω) (W : Weight) (Q : V → V → ℝ) (d : V → Ω → ℂ)
    (B : Ω → ℂ → ℂ → ℝ) (v : Fin 3 → V) (a : Fin 3 → Ω → ℂ)
    (hQ : ∀ f g : V, Q f g = ∫ p, B p (d f p) (d g p) ∂vol)
    (hA : ∀ i, d (v i) =ᵐ[vol] a i) :
    (∑ i, ∑ j, W i j * Q (v i) (v j)) = pairing vol W B a a := by
  unfold pairing
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  apply congrArg (W i j * ·)
  refine (hQ (v i) (v j)).trans (integral_congr_ae ?_)
  filter_upwards [hA i, hA j] with p hi hj
  change B p (d (v i) p) (d (v j) p) = B p (a i p) (a j p)
  rw [hi, hj]

variable {G : Geometry} {A : ThinPartAmbientL2.Cover G.group G.disjoint}
local notation "vol" => BolzaSpectralInput.nativeVolume G

private theorem trial_gradient (P : Inputs.Frame G A) (x : Fin 3 → ℝ)
    (D : Reference.H1 G A →ₗ[ℝ] (Space → ℂ))
    (hX : ∀ i, D (EnergyFrame.phi P i) =ᵐ[vol] EnergyFrame.X P i)
    (hY : ∀ i, D (EnergyFrame.corrector P x i) =ᵐ[vol] EnergyFrame.Y P x i)
    (i : Fin 3) :
    D (Budgets.trial P x i) =ᵐ[vol] (EnergyFrame.X P + EnergyFrame.Y P x) i := by
  rw [EnergyFrame.trial_eq, map_add]
  filter_upwards [hX i, hY i] with p hi hj
  change D (EnergyFrame.phi P i) p + D (EnergyFrame.corrector P x i) p =
    EnergyFrame.X P i p + EnergyFrame.Y P x i p
  rw [hi, hj]

/-- The native deformed form of the trial is the weighted pairing of the
transported Wirtinger coefficients. The member form supplies the entry readout. -/
theorem trial_pair (P : Inputs.Frame G A) (x e : Fin 3 → ℝ) (ν₀ : Space → ℂ)
    (Q : Reference.Bilin G A) (D : Reference.H1 G A →ₗ[ℝ] (Space → ℂ))
    (hQ : ∀ f g : Reference.H1 G A, Q f g = ∫ p, deform (ν₀ p) (D f p) (D g p) ∂vol)
    (hX : ∀ i, D (EnergyFrame.phi P i) =ᵐ[vol] EnergyFrame.X P i)
    (hY : ∀ i, D (EnergyFrame.corrector P x i) =ᵐ[vol] EnergyFrame.Y P x i) :
    WeightedTrace.pair (Budgets.W e) Q (Budgets.trial P x) =
      pairing vol (Budgets.W e) (fun p => deform (ν₀ p))
        (EnergyFrame.X P + EnergyFrame.Y P x) (EnergyFrame.X P + EnergyFrame.Y P x) :=
  pairing_eq vol (Budgets.W e) (fun f g => Q f g) D (fun p => deform (ν₀ p))
    (Budgets.trial P x) (EnergyFrame.X P + EnergyFrame.Y P x) hQ (trial_gradient P x D hX hY)

end Bolza.KYBall.EnergyTrialEnergy
