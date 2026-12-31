/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.EnergySymmetry
import Bolza.KYBall.AreaResponseDirections
import Bolza.NativeMixedCancellation

noncomputable section

namespace Bolza.KYBall.JoinEnergyWeightParity

open GluedCurve MeasureTheory WPNativeBolzaEvaluation EnergySymmetry
open AreaResponseVariancePointwise
open scoped BigOperators

variable {G : Geometry}

local notation "μ" => BolzaSpectralInput.nativeVolume G
local notation "U" => GeneratorTransport.sourceSelected MeasurableFrame.canonicalCover G.rho

private theorem combine_neg (z : Fin 3 → ℂ) (x : Fin 3 → ℝ) :
    combine z (-x) = -combine z x := by
  simp only [combine, Pi.neg_apply, Complex.ofReal_neg, neg_mul, Finset.sum_neg_distrib]

private theorem norm_parity (u v : ℂ) :
    ‖-u + Complex.I * v‖ ^ 2 + ‖u + Complex.I * v‖ ^ 2 =
      2 * (‖u‖ ^ 2 + ‖v‖ ^ 2) := by
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
    Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.neg_re,
    Complex.neg_im, Complex.I_re, Complex.I_im]
  ring

/-- The real and imaginary pure weights are even and their cross term is odd. -/
theorem weight_parity (ch : FormPullback.Change μ)
    (hX : ∀ i, ch.beltrami (U i) = -U i)
    (hY : ∀ i, ch.beltrami (Complex.I • U i) = Complex.I • U i)
    (x y : Budgets.Triple) :
    (fun p => wPlus G x y (ch.map p)) =ᵐ[μ] wPlus G x y ∧
    (fun p => wMinus G x y (ch.map p)) =ᵐ[μ] fun p => -wMinus G x y p := by
  have hx := NativeMixedCancellation.nativeMu_norm_swap G ch hX hY x 0
  have hy := NativeMixedCancellation.nativeMu_norm_swap G ch hX hY 0 y
  have hw := NativeMixedCancellation.nativeMu_norm_swap G ch hX hY x y
  have he : (fun p => wPlus G x y (ch.map p)) =ᵐ[μ] wPlus G x y := by
    filter_upwards [hx, hy] with p hxp hyp
    have h0 : combine (fun i => Inputs.mu G i p) 0 = 0 := by simp [combine]
    simp only [wPlus, EnergySymmetry.ν]
    rw [hxp, hyp, neg_zero, AreaResponseDirections.native_expansion G (-x) 0 p,
      AreaResponseDirections.native_expansion G x 0 p]
    simp only [combine_neg, h0, mul_zero, add_zero, norm_neg]
  refine ⟨he, ?_⟩
  filter_upwards [he, hw] with p hep hwp
  have h0 : combine (fun i => Inputs.mu G i p) 0 = 0 := by simp [combine]
  have h := norm_parity (combine (fun i => Inputs.mu G i p) x)
    (combine (fun i => Inputs.mu G i p) y)
  unfold wMinus
  rw [hep]
  simp only [Surface.w, wPlus, EnergySymmetry.ν]
  rw [hwp, AreaResponseDirections.native_expansion G (-x) y p,
    AreaResponseDirections.native_expansion G x y p,
    AreaResponseDirections.native_expansion G x 0 p,
    AreaResponseDirections.native_expansion G 0 y p]
  simp only [combine_neg, h0, mul_zero, add_zero, zero_add,
    norm_mul, Complex.norm_I, one_mul]
  linarith only [h]

end Bolza.KYBall.JoinEnergyWeightParity
