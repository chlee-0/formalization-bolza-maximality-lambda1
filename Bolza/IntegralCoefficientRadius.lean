/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.QuadraticGram
public import Mathlib.Analysis.Normed.Module.FiniteDimension

@[expose] public section
noncomputable section
namespace Bolza.IntegralCoefficientRadius
open Complex Topology MeasureTheory
open scoped ContDiff ComplexConjugate ENNReal InnerProductSpace
open GluedCurve CurveAtlas QuadraticNorm QuadraticGram

variable (C : MeasurableFrame.Cover) (rho : ∀ i k, FrameRegularity.Patch i k → ℝ)
  (hr : FrameChange.Compatible rho) (hcont : ∀ i k, Continuous (rho i k))
  (hpos : ∀ i k p, 0 < rho i k p) (vol : Measure Space) [IsFiniteMeasure vol]

/-- The specified actual integral norm, with no asserted physical WP scale. -/
def integralNorm (z : Fin 3 → ℂ) : ℝ :=
  Real.sqrt (coefficientForm C rho hr hcont hpos vol z z)

theorem integralNorm_eq_L2 (z : Fin 3 → ℂ) :
    integralNorm C rho hr hcont hpos vol z = ‖embedding C rho hr hcont hpos vol z‖ := by
  have he : coefficientForm C rho hr hcont hpos vol z z =
      ‖embedding C rho hr hcont hpos vol z‖ ^ 2 := by
    change (1 / 4 : ℝ) * (4 * inner ℝ (embedding C rho hr hcont hpos vol z)
      (embedding C rho hr hcont hpos vol z)) = _
    rw [real_inner_self_eq_norm_sq]
    ring
  rw [integralNorm, he, Real.sqrt_sq (norm_nonneg _)]

theorem integralNorm_nonneg (z : Fin 3 → ℂ) :
    0 ≤ integralNorm C rho hr hcont hpos vol z := Real.sqrt_nonneg _

theorem integralNorm_independent (D : MeasurableFrame.Cover) (z : Fin 3 → ℂ) :
    integralNorm C rho hr hcont hpos vol z = integralNorm D rho hr hcont hpos vol z := by
  rw [integralNorm, integralNorm, coefficientForm_independent C rho hr hcont hpos vol D]

theorem integralNorm_continuous : Continuous (integralNorm C rho hr hcont hpos vol) := by
  have he : integralNorm C rho hr hcont hpos vol =
      fun z => ‖embedding C rho hr hcont hpos vol z‖ := funext (integralNorm_eq_L2 C rho hr hcont hpos vol)
  rw [he]
  exact (embedding C rho hr hcont hpos vol).continuous_of_finiteDimensional.norm

theorem integralNorm_smul (r : ℝ) (z : Fin 3 → ℂ) :
    integralNorm C rho hr hcont hpos vol (r • z) = |r| * integralNorm C rho hr hcont hpos vol z := by
  rw [integralNorm_eq_L2, map_smul, norm_smul, Real.norm_eq_abs, integralNorm_eq_L2]

theorem integralNorm_add (z w : Fin 3 → ℂ) :
    integralNorm C rho hr hcont hpos vol (z + w) ≤
      integralNorm C rho hr hcont hpos vol z + integralNorm C rho hr hcont hpos vol w := by
  simp only [integralNorm_eq_L2, map_add]
  exact norm_add_le _ _

/-- The native Pi norm is the sup norm; only this elementary l1 bound is used. -/
theorem coefficientSize_le_three_norm (z : Fin 3 → ℂ) : coefficientSize z ≤ 3 * ‖z‖ := by
  calc
    _ ≤ ∑ _n : Fin 3, ‖z‖ := Finset.sum_le_sum (fun n _ => norm_le_pi_norm z n)
    _ = _ := by simp

variable [Measure.IsOpenPosMeasure vol]

theorem integralNorm_zero_iff (z : Fin 3 → ℂ) :
    integralNorm C rho hr hcont hpos vol z = 0 ↔ z = 0 := by
  rw [integralNorm_eq_L2, norm_eq_zero]
  constructor
  · intro h
    apply embedding_injective C rho hr hcont hpos vol
    simpa only [map_zero] using h
  · intro h
    simp [h]

theorem integralNorm_pos (z : Fin 3 → ℂ) (hz : z ≠ 0) :
    0 < integralNorm C rho hr hcont hpos vol z :=
  lt_of_le_of_ne (integralNorm_nonneg C rho hr hcont hpos vol z)
    (fun h => hz ((integralNorm_zero_iff C rho hr hcont hpos vol z).mp h.symm))

/-- Reuse the finite-dimensional injective-linear-map bound on the actual L2 map. -/
theorem exists_size_bound : ∃ K : ℝ, 1 ≤ K ∧ ∀ z : Fin 3 → ℂ,
    coefficientSize z ≤ K * integralNorm C rho hr hcont hpos vol z := by
  obtain ⟨A, hA, ha⟩ := (embedding C rho hr hcont hpos vol).exists_antilipschitzWith
    (LinearMap.ker_eq_bot.mpr (embedding_injective C rho hr hcont hpos vol))
  refine ⟨max 1 (3 * (A : ℝ)), le_max_left _ _, ?_⟩
  intro z
  have hl : ‖z‖ ≤ (A : ℝ) * ‖embedding C rho hr hcont hpos vol z‖ := by
    simpa only [map_zero, dist_zero_right] using ha.le_mul_dist z 0
  calc
    _ ≤ 3 * ‖z‖ := coefficientSize_le_three_norm z
    _ ≤ (3 * (A : ℝ)) * integralNorm C rho hr hcont hpos vol z := by
      rw [integralNorm_eq_L2]
      nlinarith
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _)
      (integralNorm_nonneg C rho hr hcont hpos vol z)

/-- Chosen using the canonical cover so the radius below has no cover argument. -/
def sizeConstant : ℝ := Classical.choose
  (exists_size_bound MeasurableFrame.canonicalCover rho hr hcont hpos vol)

theorem sizeConstant_ge_one : 1 ≤ sizeConstant rho hr hcont hpos vol :=
  (Classical.choose_spec (exists_size_bound MeasurableFrame.canonicalCover rho hr hcont hpos vol)).1

theorem coefficientSize_le (z : Fin 3 → ℂ) : coefficientSize z ≤
    sizeConstant rho hr hcont hpos vol * integralNorm C rho hr hcont hpos vol z := by
  rw [integralNorm_independent C rho hr hcont hpos vol MeasurableFrame.canonicalCover]
  exact (Classical.choose_spec (exists_size_bound MeasurableFrame.canonicalCover rho hr hcont hpos vol)).2 z

/-- Qualitative radius in the specified integral norm, not a WP radius. -/
def integralRadius : ℝ := radius rho hr hcont hpos / sizeConstant rho hr hcont hpos vol

theorem integralRadius_pos : 0 < integralRadius rho hr hcont hpos vol :=
  div_pos (radius_pos rho hr hcont hpos) (lt_of_lt_of_le zero_lt_one
    (sizeConstant_ge_one rho hr hcont hpos vol))

theorem ball_coefficientSize (z : Fin 3 → ℂ)
    (hz : integralNorm C rho hr hcont hpos vol z ≤ integralRadius rho hr hcont hpos vol) :
    coefficientSize z ≤ radius rho hr hcont hpos := by
  have hK : 0 < sizeConstant rho hr hcont hpos vol :=
    lt_of_lt_of_le zero_lt_one (sizeConstant_ge_one rho hr hcont hpos vol)
  calc
    _ ≤ sizeConstant rho hr hcont hpos vol * integralNorm C rho hr hcont hpos vol z :=
      coefficientSize_le C rho hr hcont hpos vol z
    _ ≤ sizeConstant rho hr hcont hpos vol * integralRadius rho hr hcont hpos vol :=
      mul_le_mul_of_nonneg_left hz hK.le
    _ = _ := by unfold integralRadius; field_simp

theorem ball_subunit (z : Fin 3 → ℂ)
    (hz : integralNorm C rho hr hcont hpos vol z ≤ integralRadius rho hr hcont hpos vol)
    (i : Bool) (k : Kind) (p : FrameRegularity.Patch i k) : ‖mu z rho i k p‖ ≤ 1 / 2 :=
  radius_bound rho hr hcont hpos z (ball_coefficientSize C rho hr hcont hpos vol z hz) i k p

/-- A genuine nonzero source direction inside the actual derived integral ball.
The densities and full-support volume are the same explicit inputs. -/
theorem exists_nonzero_in_ball : ∃ z : Fin 3 → ℂ,
    0 < integralNorm C rho hr hcont hpos vol z ∧
    integralNorm C rho hr hcont hpos vol z ≤ integralRadius rho hr hcont hpos vol ∧
    mu z rho true .zero ⟨infinity, infinity_chart⟩ ≠ 0 ∧
    ∀ i k p, ‖mu z rho i k p‖ ≤ 1 / 2 := by
  let e : Fin 3 → ℂ := Pi.single 0 1
  let N := integralNorm C rho hr hcont hpos vol e
  let eps := integralRadius rho hr hcont hpos vol
  let t : ℝ := eps / (2 * (N + 1))
  have hN : 0 ≤ N := integralNorm_nonneg C rho hr hcont hpos vol e
  have heps : 0 < eps := integralRadius_pos rho hr hcont hpos vol
  have ht : 0 < t := div_pos heps (by positivity)
  have hte : t * (2 * (N + 1)) = eps := div_mul_cancel₀ _ (by positivity)
  have hball : integralNorm C rho hr hcont hpos vol (t • e) ≤ eps := by
    rw [integralNorm_smul, abs_of_pos ht]
    change t * N ≤ eps
    nlinarith
  have hne : t • e ≠ 0 := by
    intro h
    have hv := congrFun h 0
    have hv' : (t : ℂ) = 0 := by simpa [e, Pi.single_apply, Complex.real_smul] using hv
    exact (ne_of_gt ht) (Complex.ofReal_eq_zero.mp hv')
  refine ⟨t • e, integralNorm_pos C rho hr hcont hpos vol _ hne, hball, ?_,
    ball_subunit C rho hr hcont hpos vol _ hball⟩
  have hq : QuadraticDifferential.sourceField 0 true .zero ⟨infinity, infinity_chart⟩ = -4 := by
    unfold QuadraticDifferential.sourceField
    rw [QuadraticDifferential.infinity_coordinate]
    change QuadraticDifferential.coefficient 0 true .zero 0 -
      QuadraticDifferential.coefficient 2 true .zero 0 = -4
    rw [QuadraticDifferential.branch_models.2.1, QuadraticDifferential.branch_models.2.2.1]
    norm_num
  have hz : t • e = Pi.single 0 (t : ℂ) := by
    ext n
    simp [e, Pi.single_apply, Complex.real_smul]
  rw [hz]
  unfold mu
  rw [combination_single, hq]
  apply div_ne_zero
  · have hn : (t : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt ht
    simpa using mul_ne_zero hn (show (-4 : ℂ) ≠ 0 by norm_num)
  · exact_mod_cast ne_of_gt (hpos true .zero ⟨infinity, infinity_chart⟩)

variable {J : Type*} (s : Finset J) (a b : J → ℕ) (c : J → Fin 2)
  (z : Fin 3 → ℂ) (hz : integralNorm C rho hr hcont hpos vol z ≤ integralRadius rho hr hcont hpos vol)

/-- The existing actual nonlinear form with the derived integral-ball bound. -/
def trialForm : (J → ℝ) →ₗ[ℝ] (J → ℝ) →ₗ[ℝ] ℝ :=
  QuadraticNorm.trialForm s a b c C rho hr hcont hpos vol z
    (ball_coefficientSize C rho hr hcont hpos vol z hz)

theorem trialForm_independent (D : MeasurableFrame.Cover) (u v : J → ℝ) :
    trialForm C rho hr hcont hpos vol s a b c z hz u v =
      trialForm D rho hr hcont hpos vol s a b c z
        (by rw [← integralNorm_independent C rho hr hcont hpos vol D]; exact hz) u v :=
  QuadraticNorm.trialForm_independent s a b c C rho hr hcont hpos vol z
    (ball_coefficientSize C rho hr hcont hpos vol z hz) D u v

theorem trialForm_bounds (u : J → ℝ) :
    (1 / 3) * IntrinsicTrial.referenceForm s a b c C rho hpos vol hcont u u ≤
      trialForm C rho hr hcont hpos vol s a b c z hz u u ∧
    trialForm C rho hr hcont hpos vol s a b c z hz u u ≤
      3 * IntrinsicTrial.referenceForm s a b c C rho hpos vol hcont u u :=
  QuadraticNorm.trialForm_bounds s a b c C rho hr hcont hpos vol z
    (ball_coefficientSize C rho hr hcont hpos vol z hz) u

end Bolza.IntegralCoefficientRadius
