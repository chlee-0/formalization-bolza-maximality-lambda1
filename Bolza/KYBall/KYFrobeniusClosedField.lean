/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.KYFrobeniusInverseDerivative
import Bolza.KYBall.HarmonicSphere
import Batteries.Tactic.OpenPrivate

/-! The derivative-free KY field and its sum of squared norms.
The graph formula agrees with the regular expression away from the
branch locus. The regular expression is defined at the centre. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.KYBall.KYFrobeniusClosedField

open Complex Filter Topology
open scoped ComplexConjugate
open KYInverseSchwarzRows
open HarmonicCoordinates (numerator)

open private fourthPowerGauge from Bolza.KYBall.KYInverseSchwarzRows
open private numeratorNormSum from Bolza.KYBall.HarmonicSphere

private theorem base_ne {w : ℂ} (hw : w.re < 1) : 1 - w ≠ 0 := by
  intro h
  have hRe := congrArg Complex.re h
  simp only [sub_re, one_re, zero_re] at hRe
  linarith

private theorem lower_fourth {w : ℂ} (hw : w.re < 1) :
    lowerRow w ^ 4 = (1 - w) * lowerEuler w ^ 4 := by
  unfold lowerRow gaugedRow
  rw [mul_pow]
  congr 1
  unfold fourthPowerGauge
  rw [cpow_def_of_ne_zero (base_ne hw)]
  let t := log (1 - w) * (1 / 4 : ℂ)
  change exp t ^ 4 = 1 - w
  calc
    _ = exp (t + t + t + t) := by rw [exp_add, exp_add, exp_add]; ring
    _ = _ := by
      rw [show t + t + t + t = log (1 - w) by dsimp only [t]; ring]
      exact exp_log (base_ne hw)

/-- The regular expression of the unscaled KY field on the disk. -/
def closedEta (ζ z : ℂ) (i : Fin 3) : ℂ :=
  ((1 - ‖ζ‖ ^ 2 : ℝ) : ℂ) ^ 2 *
    conj (lowerEuler (z ^ 4) ^ 4 * (-numerator i z))

/-- The factor read out by differentiating the marked inverse branch
equals the regular Euler expression wherever the graph is unramified. -/
theorem derivative_factor {C : ℝ} (hC : C ≠ 0) {zOfDisk : ℂ → ℂ} {ζ : ℂ}
    (hz : zOfDisk ζ ≠ 0) (hd : DifferentiableAt ℂ zOfDisk ζ)
    (hw : ((zOfDisk ζ) ^ 4).re < 1)
    (he : squareInverse C ∘ zOfDisk =ᶠ[𝓝 ζ] (fun u : ℂ => u ^ 2)) :
    deriv zOfDisk ζ ^ 2 / (4 * (C : ℂ) * (zOfDisk ζ ^ 5 - zOfDisk ζ)) =
      -(lowerEuler (zOfDisk ζ ^ 4) ^ 4) := by
  let z := zOfDisk ζ
  have hCc : (C : ℂ) ≠ 0 := ofReal_ne_zero.mpr hC
  rw [KYFrobeniusInverseDerivative.inverseBranch_derivative_sq hC hd hw he, lower_fourth hw]
  change (4 * (C : ℂ) * z * ((1 - z ^ 4) * lowerEuler (z ^ 4) ^ 4)) /
      (4 * (C : ℂ) * (z ^ 5 - z)) = -(lowerEuler (z ^ 4) ^ 4)
  have hDen : 4 * (C : ℂ) * (z ^ 5 - z) ≠ 0 := by
    rw [show z ^ 5 - z = -(z * (1 - z ^ 4)) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) hCc)
      (neg_ne_zero.mpr (mul_ne_zero hz (base_ne hw)))
  apply (div_eq_iff hDen).2
  ring

/-- The quotient field and regular field have the same values on the
unramified graph. -/
theorem closedEta_eq_derivative_readout {C : ℝ} (hC : C ≠ 0)
    {zOfDisk : ℂ → ℂ} {ζ : ℂ} (hz : zOfDisk ζ ≠ 0)
    (hd : DifferentiableAt ℂ zOfDisk ζ) (hw : ((zOfDisk ζ) ^ 4).re < 1)
    (he : squareInverse C ∘ zOfDisk =ᶠ[𝓝 ζ] (fun u : ℂ => u ^ 2)) (i : Fin 3) :
    ((1 - ‖ζ‖ ^ 2 : ℝ) : ℂ) ^ 2 *
        conj (numerator i (zOfDisk ζ) *
          (deriv zOfDisk ζ ^ 2 / (4 * (C : ℂ) * (zOfDisk ζ ^ 5 - zOfDisk ζ)))) =
      closedEta ζ (zOfDisk ζ) i := by
  rw [derivative_factor hC hz hd hw he, closedEta]
  congr 2 <;> ring

/-- The sum of squares used in the pointwise cap. This includes the
regular value at zero. -/
theorem closedEta_norm_sum (ζ z : ℂ) (hζ : ‖ζ‖ ≤ 1) :
    (∑ i : Fin 3, ‖closedEta ζ z i‖ ^ 2) =
      2 * ((1 - ‖ζ‖ ^ 2) ^ 2 * ‖lowerEuler (z ^ 4)‖ ^ 4 * (1 + ‖z‖ ^ 2)) ^ 2 := by
  have hR : 0 ≤ 1 - ‖ζ‖ ^ 2 := by
    have h := pow_le_pow_left₀ (norm_nonneg ζ) hζ 2
    simpa using sub_nonneg.mpr h
  have h := numeratorNormSum z
  rw [normSq_eq_norm_sq] at h
  simp only [closedEta, norm_mul, norm_pow, norm_conj, norm_neg, norm_real,
    Real.norm_eq_abs, abs_of_nonneg hR, mul_pow, ← mul_assoc]
  rw [← Finset.mul_sum, h]
  ring

theorem closedEta_center (i : Fin 3) : closedEta 0 0 i = ![-1, I, 0] i := by
  have h0 : lowerEuler 0 = 1 :=
    ThinPartVertexEulerIntegral.euler_zero (1 / 8) (1 / 4) (7 / 8) (by norm_num) (by norm_num)
  fin_cases i <;> norm_num [closedEta, h0, numerator, map_neg, conj_I]

end Bolza.KYBall.KYFrobeniusClosedField

#print axioms Bolza.KYBall.KYFrobeniusClosedField.derivative_factor
#print axioms Bolza.KYBall.KYFrobeniusClosedField.closedEta_eq_derivative_readout
#print axioms Bolza.KYBall.KYFrobeniusClosedField.closedEta_norm_sum
#print axioms Bolza.KYBall.KYFrobeniusClosedField.closedEta_center
