/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.EnergySymmetry
import Bolza.KYBall.HarmonicPointwise

noncomputable section

namespace Bolza.KYBall.EnergyDirection

open MeasureTheory GluedCurve WPNativeBolzaEvaluation EnergySymmetry
open scoped BigOperators

private theorem selected (G : Geometry) (x y : Fin 3 → ℝ) (p : Space) :
    ν G x y p = HarmonicBasis.directionCoefficient G x p +
      Complex.I * HarmonicBasis.directionCoefficient G y p := by
  change T3NativeFullEnergy.nativeMu G x y p = _
  rw [T3NativeFullEnergy.nativeMu_field G x y]
  exact HarmonicDirection.selected_direction G x y p

private theorem zero (G : Geometry) (p : Space) : HarmonicBasis.directionCoefficient G 0 p = 0 := by
  simp [HarmonicBasis.directionCoefficient]

private theorem norm_real (G : Geometry) (x : Fin 3 → ℝ) (p : Space) :
    ‖ν G x 0 p‖ = ‖HarmonicBasis.directionCoefficient G x p‖ := by
  rw [selected, zero, mul_zero, add_zero]

private theorem norm_imag (G : Geometry) (y : Fin 3 → ℝ) (p : Space) :
    ‖ν G 0 y p‖ = ‖HarmonicBasis.directionCoefficient G y p‖ := by
  rw [selected, zero, zero_add, norm_mul, Complex.norm_I, one_mul]

private theorem S_eq (G : Geometry) (p : Space) : HarmonicBasis.S G p = Inputs.S G p := by
  unfold HarmonicBasis.S Inputs.S
  exact Finset.sum_congr rfl fun i _ => by rw [Inputs.mu_eq_nativeMu] <;> rfl

/-- Instantiate KY's pointwise cubic estimates using the checked harmonic basis. -/
theorem direction (P : Inputs.Frame G A) (hP : Inputs.Bounds P)
    (x y : Fin 3 → ℝ) (t : ℝ) (ht : TraceQuadSlot.sq x + TraceQuadSlot.sq y = t ^ 2) :
    Direction G x y t := by
  refine ⟨fun p => ?_, ae_of_all _ fun p => ?_, ?_⟩
  · simp only [selected, zero, mul_zero, zero_add, add_zero]
  · have hx := HarmonicPointwise.direction_pointwise G x p
    have hy := HarmonicPointwise.direction_pointwise G y p
    rw [S_eq] at hx hy
    unfold wPlus cap
    rw [norm_real, norm_imag]
    calc
      _ ≤ Inputs.S G p * TraceQuadSlot.sq x / 2 +
          Inputs.S G p * TraceQuadSlot.sq y / 2 := add_le_add hx hy
      _ = _ := by rw [← ht]; ring
  · filter_upwards [hP.beltrami] with p hp
    have hy := HarmonicPointwise.direction_pointwise G y p
    rw [S_eq] at hy
    rw [norm_imag]
    have hq : 0 ≤ TraceQuadSlot.sq y := Finset.sum_nonneg fun i _ => sq_nonneg _
    change ‖HarmonicBasis.directionCoefficient G y p‖ ^ 2 ≤
      Inputs.S G p * TraceQuadSlot.sq y / 2 at hy
    have hsq := mul_le_mul_of_nonneg_right hp hq
    have hroot : (Budgets.euclideanNorm y) ^ 2 = TraceQuadSlot.sq y := Real.sq_sqrt hq
    have hle : ‖HarmonicBasis.directionCoefficient G y p‖ ^ 2 ≤
        (0.378 * Budgets.euclideanNorm y) ^ 2 := by
      rw [mul_pow, hroot]
      calc
        _ ≤ Inputs.S G p * TraceQuadSlot.sq y / 2 := hy
        _ ≤ (2 * 0.378 ^ 2 * TraceQuadSlot.sq y) / 2 :=
          div_le_div_of_nonneg_right hsq (by norm_num)
        _ = _ := by ring
    exact (le_abs_self _).trans (abs_le_of_sq_le_sq hle (by
      exact mul_nonneg (by norm_num) (Real.sqrt_nonneg _)))

end Bolza.KYBall.EnergyDirection
