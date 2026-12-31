/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.EnergyFrame
import Bolza.KYBall.EnergyIntegral

noncomputable section

namespace Bolza.KYBall.EnergySymmetry

open MeasureTheory GluedCurve WPNativeBolzaEvaluation EnergyIntegral
open scoped BigOperators

variable {G : Geometry} {A : ThinPartAmbientL2.Cover G.group G.disjoint}

abbrev ν (G : Geometry) (x y : Fin 3 → ℝ) := T3NativeFullEnergy.nativeMu G x y

def wPlus (G : Geometry) (x y : Fin 3 → ℝ) (p : Space) : ℝ :=
  ‖ν G x 0 p‖ ^ 2 + ‖ν G 0 y p‖ ^ 2

def wMinus (G : Geometry) (x y : Fin 3 → ℝ) (p : Space) : ℝ :=
  Surface.w G x y p - wPlus G x y p

def cap (G : Geometry) (t : ℝ) (p : Space) : ℝ := Inputs.S G p * t ^ 2 / 2

def LX (P : Inputs.Frame G A) (ν₀ : Space → ℂ) (p : Space) : ℝ :=
  pairAt 1 (lin (ν₀ p)) (fun i => EnergyFrame.X P i p) (fun i => EnergyFrame.X P i p)

def XY (P : Inputs.Frame G A) (x : Fin 3 → ℝ) (p : Space) : ℝ :=
  pairAt 1 base (fun i => EnergyFrame.X P i p) (fun i => EnergyFrame.Y P x i p)

/-- The KY Gram and orthogonality readouts on the native trial. The join supplies the rotation
and antipodal calculations that give them. -/
structure Gram (P : Inputs.Frame G A) (x y : Fin 3 → ℝ) : Prop where
  orthogonal : ∀ i j, Reference.mass G A (EnergyFrame.phi P i)
    (EnergyFrame.corrector P x j) = 0
  mass : ∀ e, WeightedTrace.pair (Budgets.W e) (Reference.mass G A)
    (EnergyFrame.corrector P x) = Inputs.NZ P 0 * Budgets.h x e
  energy : ∀ e, WeightedTrace.pair (Budgets.W e) (Reference.energy G A)
    (EnergyFrame.corrector P x) = Inputs.HZ P 0 * Budgets.h x e
  mixed : ∀ e, 2 * pairing (BolzaSpectralInput.nativeVolume G) (Budgets.W e)
    (fun p => lin (ν G x y p)) (EnergyFrame.X P) (EnergyFrame.Y P x) =
      -(Inputs.bZ P 0) * Budgets.h x e

/-- The KY integral cancellations on the native frame. Each field is a separate
integral identity before the cubic bound is applied. -/
structure Cancellation (P : Inputs.Frame G A) (x y : Fin 3 → ℝ) (t : ℝ) : Prop where
  squared : (∫ p, Surface.w G x y p * Inputs.gradSquare P p
    ∂BolzaSpectralInput.nativeVolume G) = Inputs.D P * t ^ 2 / 2
  corrector : (∫ p, pairAt 1 (lin (ν G x y p))
    (fun i => EnergyFrame.Y P x i p) (fun i => EnergyFrame.Y P x i p)
    ∂BolzaSpectralInput.nativeVolume G) = 0
  evenCross : (∫ p, wPlus G x y p * XY P x p ∂BolzaSpectralInput.nativeVolume G) = 0
  oddCross : (∫ p, wMinus G x y p * XY P x p ∂BolzaSpectralInput.nativeVolume G) = 0
  evenReal : (∫ p, wPlus G x y p * LX P (ν G x 0) p ∂BolzaSpectralInput.nativeVolume G) = 0
  oddReal : (∫ p, wMinus G x y p * LX P (ν G x 0) p ∂BolzaSpectralInput.nativeVolume G) = 0
  oddImag : (∫ p, wMinus G x y p * LX P (ν G 0 y) p ∂BolzaSpectralInput.nativeVolume G) = 0
  isotropic : (∫ p, cap G t p * LX P (ν G 0 y) p ∂BolzaSpectralInput.nativeVolume G) = 0
  oddSquared : (∫ p, wMinus G x y p * Inputs.gradSquare P p
    ∂BolzaSpectralInput.nativeVolume G) = 0

/-- Pointwise readouts of the harmonic basis in KY. -/
structure Direction (G : Geometry) (x y : Fin 3 → ℝ) (t : ℝ) : Prop where
  split : ∀ p, ν G x y p = ν G x 0 p + ν G 0 y p
  cap_bound : ∀ᵐ p ∂BolzaSpectralInput.nativeVolume G, wPlus G x y p ≤ cap G t p
  imag_bound : ∀ᵐ p ∂BolzaSpectralInput.nativeVolume G,
    ‖ν G 0 y p‖ ≤ 0.378 * Budgets.euclideanNorm y

end Bolza.KYBall.EnergySymmetry
