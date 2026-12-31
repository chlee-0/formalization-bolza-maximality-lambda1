/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.Energy
import Bolza.KYBall.JoinDirection
import Bolza.KYBall.JoinEnergyGram
import Bolza.KYBall.JoinEnergyParity
import Bolza.KYBall.JoinEnergyLinearParity

noncomputable section

namespace Bolza.KYBall.JoinEnergyInputs

open WPNativeBolzaEvaluation NativeRegionTwoFamily GluedCurve MeasureTheory
open EnergySymmetry EnergyIntegral

variable {G : Geometry} {A : ThinPartAmbientL2.Cover G.group G.disjoint}

local notation "μ" => BolzaSpectralInput.nativeVolume G

/-- The remaining native K5 integrals, before the inner-energy estimate is applied. -/
structure Remaining (P : Inputs.Frame G A) (x y : Budgets.Triple) (t : ℝ) : Prop where
  mixed : ∀ e, 2 * pairing μ (Budgets.W e) (fun p => lin (ν G x y p))
    (EnergyFrame.X P) (EnergyFrame.Y P x) = -(Inputs.bZ P 0) * Budgets.h x e
  squared : (∫ p, Surface.w G x y p * Inputs.gradSquare P p ∂μ) = Inputs.D P * t ^ 2 / 2
  corrector : (∫ p, pairAt 1 (lin (ν G x y p))
    (fun i => EnergyFrame.Y P x i p) (fun i => EnergyFrame.Y P x i p) ∂μ) = 0
  oddCross : (∫ p, wMinus G x y p * XY P x p ∂μ) = 0
  oddReal : (∫ p, wMinus G x y p * LX P (ν G x 0) p ∂μ) = 0
  isotropic : (∫ p, cap G t p * LX P (ν G 0 y) p ∂μ) = 0

theorem gram_of_upstream (P : Inputs.Frame G A) (x y : Budgets.Triple) (t : ℝ)
    (h : Remaining P x y t) : Gram P x y :=
  ⟨JoinEnergyGram.orthogonal P x, JoinEnergyGram.mass P x, JoinEnergyGram.energy P x, h.mixed⟩

theorem cancellation_of_upstream (P : Inputs.Frame G A) (x y : Budgets.Triple) (t : ℝ)
    (h : Remaining P x y t) : Cancellation P x y t := by
  obtain ⟨hCross, hSquared⟩ := JoinEnergyParity.weight_cancellations P x y
  obtain ⟨hReal, hImag⟩ := JoinEnergyLinearParity.linear_cancellations P x y
  exact ⟨h.squared, h.corrector, hCross, h.oddCross, hReal, h.oddReal, hImag,
    h.isotropic, hSquared⟩

theorem inner_energy_of_upstream
    {x y : Budgets.Triple} {hS : S_B} {hs : T3NativeAnalyticInputsBoundEq.bound x y < 1}
    {m : MemberCover G x y hS hs} (forms : Surface.Forms A m)
    (P : Inputs.Frame G A) (inp : Inputs.Bounds P) {t : ℝ} (ht : 0 ≤ t) (htop : t ≤ 3 / 10)
    (hrad : TraceQuadSlot.sq x + TraceQuadSlot.sq y = t ^ 2)
    (h : Remaining P x y t) :
    Budgets.InnerEnergy forms P t :=
  Energy.innerEnergy_of_upstream forms P inp (by linarith only [htop]) hrad
    (JoinDirection.k_le G P inp x y t ht hrad) (gram_of_upstream P x y t h)
    (cancellation_of_upstream P x y t h)

end Bolza.KYBall.JoinEnergyInputs
