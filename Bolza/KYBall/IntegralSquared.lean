/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.IntegralSquaredRotations
import Bolza.KYBall.JoinEnergyParity
import Bolza.KYBall.JoinDirection
import Bolza.KYBall.EnergyDirection
import Bolza.KYBall.EnergyIntegrability

noncomputable section

namespace Bolza.KYBall.IntegralSquared

open GluedCurve MeasureTheory WPNativeBolzaEvaluation EnergySymmetry
open IntegralSquaredRotations
open scoped BigOperators ENNReal

variable {G : Geometry} {A : ThinPartAmbientL2.Cover G.group G.disjoint}

local notation "μ" => BolzaSpectralInput.nativeVolume G

private abbrev density (P : Inputs.Frame G A) (p : Space) : ℝ :=
  Inputs.S G p * Inputs.gradSquare P p

private theorem grad_integrable (P : Inputs.Frame G A) : Integrable (Inputs.gradSquare P) μ :=
  integrable_finsetSum _ fun i _ => JoinBeta.grad_integrable P i i

private theorem density_integrable (P : Inputs.Frame G A) (inp : Inputs.Bounds P) :
    Integrable (density P) μ :=
  (grad_integrable P).mul_of_top_right (JoinBeta.S_top P inp)

private theorem moment_integrable (P : Inputs.Frame G A) (inp : Inputs.Bounds P) (i j : Fin 3) :
    Integrable (moment P i j) μ := by
  have hi := (density_integrable P inp).mul_of_top_right (JoinBeta.round_top (G := G) i)
  have hj := hi.mul_of_top_right (JoinBeta.round_top (G := G) j)
  refine hj.congr (ae_of_all _ fun p => ?_)
  simp only [Pi.mul_apply, moment]
  ring

private theorem moment_diag (P : Inputs.Frame G A) (inp : Inputs.Bounds P) (i : Fin 3) :
    (∫ p, moment P i i p ∂μ) = (∫ p, density P p ∂μ) / 3 := by
  let d (j : Fin 3) := ∫ p, moment P j j p ∂μ
  have h₁ : d 1 = d 0 := moment_cycle P 1
  have h₂ : d 2 = d 1 := moment_cycle P 2
  have hsum : (∑ j : Fin 3, d j) = ∫ p, density P p ∂μ := by
    change (∑ j : Fin 3, ∫ p, moment P j j p ∂μ) = _
    rw [← integral_finsetSum _ (fun j _ => moment_integrable P inp j j)]
    apply integral_congr_ae
    exact ae_of_all _ fun p => by
      simp only [moment, ← Finset.mul_sum, ← pow_two, Fin.sum_univ_three, JoinBeta.round_unit,
        mul_one, density]
  rw [Fin.sum_univ_three] at hsum
  change d i = _
  fin_cases i
  · change d 0 = _
    linarith only [hsum, h₁, h₂]
  · change d 1 = _
    linarith only [hsum, h₁, h₂]
  · change d 2 = _
    linarith only [hsum, h₁, h₂]

private theorem dot_expand (P : Inputs.Frame G A) (q : Budgets.Triple) (p : Space) :
    density P p * Budgets.dot q (Budgets.round p) ^ 2 =
      ∑ i, ∑ j, (q i * q j) * moment P i j p := by
  simp only [Budgets.dot, moment, Fin.sum_univ_three]
  ring

private theorem dot_integrable (P : Inputs.Frame G A) (inp : Inputs.Bounds P) (q : Budgets.Triple) :
    Integrable (fun p => density P p * Budgets.dot q (Budgets.round p) ^ 2) μ := by
  simp only [dot_expand]
  exact integrable_finsetSum _ fun i _ =>
    integrable_finsetSum _ fun j _ => (moment_integrable P inp i j).const_mul _

private theorem dot_integral (P : Inputs.Frame G A) (inp : Inputs.Bounds P) (q : Budgets.Triple) :
    (∫ p, density P p * Budgets.dot q (Budgets.round p) ^ 2 ∂μ) =
      (TraceQuadSlot.sq q / 3) * ∫ p, density P p ∂μ := by
  have hw (i j : Fin 3) := (moment_integrable P inp i j).const_mul (q i * q j)
  have h (i j : Fin 3) : (∫ p, moment P i j p ∂μ) =
      if i = j then (∫ p, density P p ∂μ) / 3 else 0 := by
    by_cases hij : i = j
    · subst j
      rw [if_pos rfl]
      exact moment_diag P inp i
    · simpa only [if_neg hij] using moment_off P i j hij
  have hrow (i : Fin 3) :
      (∫ p, ∑ j, (q i * q j) * moment P i j p ∂μ) =
        ∑ j, (q i * q j) * (if i = j then (∫ p, density P p ∂μ) / 3 else 0) := by
    rw [integral_finsetSum _ (fun j _ => hw i j)]
    simp only [integral_const_mul, h]
  rw [show (fun p => density P p * Budgets.dot q (Budgets.round p) ^ 2) =
    (fun p => ∑ i, ∑ j, (q i * q j) * moment P i j p) from funext (dot_expand P q)]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hw i j)]
  simp only [hrow, mul_ite, mul_zero,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true, ← Finset.sum_mul, ← pow_two,
    TraceQuadSlot.sq]
  ring

private theorem pure_eq (P : Inputs.Frame G A) (q : Budgets.Triple) :
    (fun p => ‖HarmonicBasis.directionCoefficient G q p‖ ^ 2 * Inputs.gradSquare P p) =
      fun p => (TraceQuadSlot.sq q / 2) * density P p -
        (1 / 2 : ℝ) * (density P p * Budgets.dot q (Budgets.round p) ^ 2) := by
  funext p
  have h := JoinDirection.direction_square G q p
  dsimp only [density]
  linear_combination (Inputs.gradSquare P p / 2) * h

private theorem pure_integrable (P : Inputs.Frame G A) (inp : Inputs.Bounds P) (q : Budgets.Triple) :
    Integrable (fun p => ‖HarmonicBasis.directionCoefficient G q p‖ ^ 2 * Inputs.gradSquare P p) μ := by
  rw [pure_eq]
  exact ((density_integrable P inp).const_mul _).sub ((dot_integrable P inp q).const_mul _)

private theorem pure_integral (P : Inputs.Frame G A) (inp : Inputs.Bounds P) (q : Budgets.Triple) :
    (∫ p, ‖HarmonicBasis.directionCoefficient G q p‖ ^ 2 * Inputs.gradSquare P p ∂μ) =
      Inputs.D P * TraceQuadSlot.sq q / 2 := by
  rw [pure_eq, integral_sub ((density_integrable P inp).const_mul _)
    ((dot_integrable P inp q).const_mul _), integral_const_mul, integral_const_mul, dot_integral P inp]
  unfold Inputs.D
  ring

private theorem wPlus_eq (x y : Budgets.Triple) (p : Space) :
    wPlus G x y p = ‖HarmonicBasis.directionCoefficient G x p‖ ^ 2 +
      ‖HarmonicBasis.directionCoefficient G y p‖ ^ 2 := by
  have hz : HarmonicBasis.directionCoefficient G 0 p = 0 := by
    simp [HarmonicBasis.directionCoefficient]
  unfold wPlus
  simp only [ν, JoinDirection.direction_decomposition, hz, mul_zero, add_zero, zero_add,
    norm_mul, Complex.norm_I, one_mul]

private theorem weight_integrable (P : Inputs.Frame G A) (inp : Inputs.Bounds P)
    (x y : Budgets.Triple) {t : ℝ} (hrad : TraceQuadSlot.sq x + TraceQuadSlot.sq y = t ^ 2) :
    Integrable (fun p => Surface.w G x y p * Inputs.gradSquare P p) μ := by
  have hν := T3NativeAnalyticInputsBoundEq.measurable G x y
  apply EnergyIntegrability.bounded_mul (grad_integrable P)
    ((hν.norm.pow_const 2).aestronglyMeasurable) (K := 2 * 0.378 ^ 2 * t ^ 2)
  have hd := EnergyDirection.direction P inp x y t hrad
  filter_upwards [hd.cap_bound, inp.beltrami] with p hp hS
  have hw : Surface.w G x y p ≤ Inputs.S G p * t ^ 2 := by
    have ha := norm_add_sq_real (ν G x 0 p) (ν G 0 y p)
    have hb := norm_sub_sq_real (ν G x 0 p) (ν G 0 y p)
    rw [← hd.split p] at ha
    change ‖ν G x y p‖ ^ 2 ≤ _
    change ‖ν G x 0 p‖ ^ 2 + ‖ν G 0 y p‖ ^ 2 ≤ Inputs.S G p * t ^ 2 / 2 at hp
    linarith only [ha, hb, hp, sq_nonneg ‖ν G x 0 p - ν G 0 y p‖]
  change ‖Surface.w G x y p‖ ≤ _
  rw [Real.norm_of_nonneg (show 0 ≤ Surface.w G x y p from sq_nonneg _)]
  exact hw.trans (mul_le_mul_of_nonneg_right hS (sq_nonneg t))

/-- The radial pure-direction moment is the same on
the real and imaginary axes, and the mixed term cancels by antipodal parity. -/
theorem squared (P : Inputs.Frame G A) (inp : Inputs.Bounds P)
    (x y : Budgets.Triple) {t : ℝ} (hrad : TraceQuadSlot.sq x + TraceQuadSlot.sq y = t ^ 2) :
    (∫ p, Surface.w G x y p * Inputs.gradSquare P p ∂μ) = Inputs.D P * t ^ 2 / 2 := by
  have hPlus : Integrable (fun p => wPlus G x y p * Inputs.gradSquare P p) μ := by
    simp only [wPlus_eq, add_mul]
    exact (pure_integrable P inp x).add (pure_integrable P inp y)
  have hOdd := (JoinEnergyParity.weight_cancellations P x y).2
  rw [show (fun p => wMinus G x y p * Inputs.gradSquare P p) =
    (fun p => Surface.w G x y p * Inputs.gradSquare P p - wPlus G x y p * Inputs.gradSquare P p)
    from funext fun p => sub_mul _ _ _,
    integral_sub (weight_integrable P inp x y hrad) hPlus] at hOdd
  have hSum : (∫ p, wPlus G x y p * Inputs.gradSquare P p ∂μ) =
      Inputs.D P * TraceQuadSlot.sq x / 2 + Inputs.D P * TraceQuadSlot.sq y / 2 := by
    simp only [wPlus_eq, add_mul]
    rw [integral_add (pure_integrable P inp x) (pure_integrable P inp y), pure_integral P inp,
      pure_integral P inp]
  rw [← hrad]
  linarith only [hOdd, hSum]

end Bolza.KYBall.IntegralSquared
