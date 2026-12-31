/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Mathlib.Analysis.Analytic.OfScalars
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Normed.Ring.InfiniteSum

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.NativeMemberAnalyticODE

open Complex Filter
open scoped BigOperators ENNReal NNReal Topology

/-- Power-series coefficients for the scalar equation with the independent
variable scaled to unit radius. -/
def solutionCoefficients (a : ℕ → ℂ) (c₀ c₁ : ℂ) : ℕ → ℂ
  | 0 => c₀
  | 1 => c₁
  | n + 2 =>
      (∑ j ∈ Finset.range (n + 1), a j * solutionCoefficients a c₀ c₁ (n - j)) /
        (((n + 2) * (n + 1) : ℕ) : ℂ)
termination_by n => n
decreasing_by omega

/-- Bounding each scaled input coefficient by 2 gives a uniform bound
on the solution coefficients. -/
theorem norm_solutionCoefficients_le (a : ℕ → ℂ) (c₀ c₁ : ℂ) (C : ℝ)
    (ha : ∀ n, ‖a n‖ ≤ 2) (h₀ : ‖c₀‖ ≤ C) (h₁ : ‖c₁‖ ≤ C) (n : ℕ) :
    ‖solutionCoefficients a c₀ c₁ n‖ ≤ C := by
  have hC := (norm_nonneg c₀).trans h₀
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | n
    · simpa only [solutionCoefficients] using h₀
    rcases n with _ | n
    · change ‖solutionCoefficients a c₀ c₁ (1 : ℕ)‖ ≤ C
      simpa only [solutionCoefficients] using h₁
    have hDen : 0 < ((((n + 2) * (n + 1) : ℕ) : ℝ)) := by positivity
    rw [solutionCoefficients, norm_div, Complex.norm_natCast, div_le_iff₀ hDen]
    calc
      _ ≤ ∑ j ∈ Finset.range (n + 1), ‖a j * solutionCoefficients a c₀ c₁ (n - j)‖ :=
        norm_sum_le _ _
      _ ≤ ∑ _j ∈ Finset.range (n + 1), (2 * C) := by
        apply Finset.sum_le_sum
        intro j _
        rw [norm_mul]
        exact mul_le_mul (ha j) (ih (n - j) (by omega)) (norm_nonneg _) (by norm_num)
      _ = C * (2 * ((n : ℝ) + 1)) := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
        ring
      _ ≤ _ := by
        push_cast
        apply mul_le_mul_of_nonneg_left _ hC
        exact mul_le_mul_of_nonneg_right
          (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)

private theorem unit_disk_ofScalars (a : ℕ → ℂ) (C : ℝ) (ha : ∀ n, ‖a n‖ ≤ C) :
    HasFPowerSeriesOnBall (FormalMultilinearSeries.ofScalarsSum a)
      (FormalMultilinearSeries.ofScalars ℂ a) 0 1 := by
  let p := FormalMultilinearSeries.ofScalars ℂ a
  have hr : 1 ≤ p.radius := by
    simpa using p.le_radius_of_bound C (r := 1) (fun n => by
      simpa only [p, NNReal.coe_one, one_pow, mul_one, FormalMultilinearSeries.ofScalars_norm]
        using ha n)
  exact (p.hasFPowerSeriesOnBall (zero_lt_one.trans_le hr)).mono zero_lt_one hr

/-- The coefficient estimate yields an analytic sum on the open unit disk. -/
theorem solution_series_analytic (a : ℕ → ℂ) (c₀ c₁ : ℂ) (C : ℝ)
    (ha : ∀ n, ‖a n‖ ≤ 2) (h₀ : ‖c₀‖ ≤ C) (h₁ : ‖c₁‖ ≤ C) :
    let p := FormalMultilinearSeries.ofScalars ℂ (solutionCoefficients a c₀ c₁)
    AnalyticOnNhd ℂ p.sum (Metric.eball 0 1) :=
  (unit_disk_ofScalars _ C (norm_solutionCoefficients_le a c₀ c₁ C ha h₀ h₁)).analyticOnNhd

private def derivCoefficients (a : ℕ → ℂ) (n : ℕ) : ℂ :=
  ((n + 1 : ℕ) : ℂ) * a (n + 1)

private theorem deriv_ofScalarsSeries {f : ℂ → ℂ} {a : ℕ → ℂ} {z : ℂ} {r : ℝ≥0∞}
    (hf : HasFPowerSeriesOnBall f (FormalMultilinearSeries.ofScalars ℂ a) z r) :
    HasFPowerSeriesOnBall (deriv f) (FormalMultilinearSeries.ofScalars ℂ
      (derivCoefficients a)) z r := by
  let p := FormalMultilinearSeries.ofScalars ℂ a
  let eval := ContinuousLinearMap.apply ℂ ℂ (1 : ℂ)
  have heq : eval ∘ fderiv ℂ f = deriv f := by
    funext w
    change fderiv ℂ f w 1 = deriv f w
    rw [fderiv_eq_deriv_mul, mul_one]
  have hseries : eval.compFormalMultilinearSeries p.derivSeries =
      FormalMultilinearSeries.ofScalars ℂ (derivCoefficients a) := by
    let lhs := eval.compFormalMultilinearSeries p.derivSeries
    let rhs := FormalMultilinearSeries.ofScalars ℂ (derivCoefficients a)
    change lhs = rhs
    funext n
    have hCoeff : lhs.coeff n = rhs.coeff n := by
      change p.derivSeries.coeff n 1 = rhs.coeff n
      rw [FormalMultilinearSeries.derivSeries_coeff_one]
      have hScalarCoeff (b : ℕ → ℂ) (k : ℕ) :
          (FormalMultilinearSeries.ofScalars ℂ b).coeff k = b k := by
        change FormalMultilinearSeries.ofScalars ℂ b k (fun _ => (1 : ℂ)) = b k
        rw [FormalMultilinearSeries.ofScalars_apply_eq, one_pow, smul_eq_mul, mul_one]
      rw [show p.coeff (n + 1) = a (n + 1) from hScalarCoeff a (n + 1),
        show rhs.coeff n = derivCoefficients a n from hScalarCoeff _ n]
      simp [derivCoefficients, nsmul_eq_mul]
    rw [← lhs.mkPiRing_coeff_eq n, ← rhs.mkPiRing_coeff_eq n, hCoeff]
  have hEval := eval.comp_hasFPowerSeriesOnBall hf.fderiv
  change HasFPowerSeriesOnBall (eval ∘ fderiv ℂ f)
    (eval.compFormalMultilinearSeries p.derivSeries) z r at hEval
  rw [heq, hseries] at hEval
  exact hEval

private theorem second_deriv_coefficient (a : ℕ → ℂ) (c₀ c₁ : ℂ) (n : ℕ) :
    derivCoefficients (derivCoefficients (solutionCoefficients a c₀ c₁)) n =
      ∑ j ∈ Finset.range (n + 1), a j * solutionCoefficients a c₀ c₁ (n - j) := by
  change (((n + 1 : ℕ) : ℂ) * (((n + 2 : ℕ) : ℂ) *
    solutionCoefficients a c₀ c₁ (n + 2))) = _
  have hDen : (((n + 2) * (n + 1) : ℕ) : ℂ) ≠ 0 := by
    exact_mod_cast (show (n + 2) * (n + 1) ≠ 0 by positivity)
  rw [solutionCoefficients, ← mul_assoc, mul_comm (((n + 1 : ℕ) : ℂ)), ← Nat.cast_mul,
    mul_div_cancel₀ _ hDen]

set_option maxHeartbeats 1500000 in
/-- The power series built from the recurrence solves the scaled
holomorphic ODE and has the two specified initial data. -/
theorem solution_series_ode (a : ℕ → ℂ) (c₀ c₁ : ℂ) (C : ℝ)
    (ha : ∀ n, ‖a n‖ ≤ 2) (h₀ : ‖c₀‖ ≤ C) (h₁ : ‖c₁‖ ≤ C) :
    let p := FormalMultilinearSeries.ofScalarsSum (solutionCoefficients a c₀ c₁)
    p 0 = c₀ ∧ deriv p 0 = c₁ ∧
      ∀ z ∈ Metric.eball 0 1, deriv (deriv p) z =
        FormalMultilinearSeries.ofScalarsSum a z * p z := by
  let b := solutionCoefficients a c₀ c₁
  let p : ℂ → ℂ := FormalMultilinearSeries.ofScalarsSum b
  have hA := unit_disk_ofScalars a 2 ha
  have hB := unit_disk_ofScalars b C (norm_solutionCoefficients_le a c₀ c₁ C ha h₀ h₁)
  have hD := deriv_ofScalarsSeries hB
  have hDD := deriv_ofScalarsSeries hD
  refine ⟨?_, ?_, ?_⟩
  · simp [p, b, solutionCoefficients]
  · have h := hD.coeff_zero (fun _ => (1 : ℂ))
    change (FormalMultilinearSeries.ofScalars ℂ (derivCoefficients b)).coeff 0 =
      deriv p 0 at h
    simpa [derivCoefficients, b, solutionCoefficients] using h.symm
  · intro z hz
    have hANorm : Summable fun n => ‖a n * z ^ n‖ := by
      simpa only [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul] using
        (FormalMultilinearSeries.ofScalars ℂ a).summable_norm_apply
          (lt_of_lt_of_le hz hA.r_le)
    have hBNorm : Summable fun n => ‖b n * z ^ n‖ := by
      simpa only [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul] using
        (FormalMultilinearSeries.ofScalars ℂ b).summable_norm_apply
          (lt_of_lt_of_le hz hB.r_le)
    calc
      deriv (deriv p) z = ∑' n : ℕ, derivCoefficients (derivCoefficients b) n * z ^ n := by
        simpa only [zero_add, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul] using
          (hDD.hasSum hz).tsum_eq.symm
      _ = ∑' n : ℕ, ∑ j ∈ Finset.range (n + 1), (a j * z ^ j) * (b (n - j) * z ^ (n - j)) := by
        apply tsum_congr
        intro n
        rw [second_deriv_coefficient, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro j hj
        have hle : j ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
        rw [show z ^ n = z ^ j * z ^ (n - j) by rw [← pow_add, Nat.add_sub_of_le hle]]
        ring
      _ = FormalMultilinearSeries.ofScalarsSum a z * p z := by
        simpa only [p, FormalMultilinearSeries.ofScalars_sum_eq, smul_eq_mul] using
          (tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hANorm hBNorm).symm

/-- A change of scale turns the given analytic coefficient into the
coefficient used by the scaled ODE. -/
theorem rescaled_coefficient_sum {q : ℂ → ℂ} {p : FormalMultilinearSeries ℂ ℂ ℂ}
    {v₀ : ℂ} {r : ℝ≥0∞} (h : HasFPowerSeriesOnBall q p v₀ r) (ρ s : ℂ)
    (hs : ρ * s ∈ Metric.eball 0 r) :
    FormalMultilinearSeries.ofScalarsSum (fun n => ρ ^ (n + 2) * p.coeff n) s =
      ρ ^ 2 * q (v₀ + ρ * s) := by
  rw [FormalMultilinearSeries.ofScalars_sum_eq]
  calc
    _ = ∑' n : ℕ, ρ ^ 2 * p n (fun _ => ρ * s) := by
      apply tsum_congr
      intro n
      simp only [FormalMultilinearSeries.apply_eq_pow_smul_coeff, smul_eq_mul, mul_pow, pow_add]
      ring
    _ = _ := ((h.hasSum hs).mul_left (ρ ^ 2)).tsum_eq

/-- Shrinking inside the analytic coefficient's convergence ball bounds
all coefficients of the scaled equation by the recurrence budget. -/
theorem exists_coefficient_scale {q : ℂ → ℂ} {p : FormalMultilinearSeries ℂ ℂ ℂ}
    {v₀ : ℂ} {r : ℝ≥0∞} (h : HasFPowerSeriesOnBall q p v₀ r) :
    ∃ ρ : ℝ≥0, 0 < ρ ∧ (ρ : ℝ≥0∞) < r ∧
      ∀ n, ‖((ρ : ℝ) : ℂ) ^ (n + 2) * p.coeff n‖ ≤ 2 := by
  obtain ⟨R, hR, hRr⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp h.r_pos
  have hRpos : 0 < R := by exact_mod_cast hR
  obtain ⟨M, hM, hBound⟩ := p.norm_mul_pow_le_of_lt_radius (hRr.trans_le h.r_le)
  let T : ℝ≥0 := ⟨1 / (M + 1), by positivity⟩
  let ρ := min R T
  have hρ : 0 < ρ := lt_min hRpos (by change (0 : ℝ) < 1 / (M + 1); positivity)
  have hρR : ρ ≤ R := min_le_left R T
  have hρT : ρ ≤ T := min_le_right R T
  have hρpos : (0 : ℝ) < ρ := by exact_mod_cast hρ
  have hρR' : (ρ : ℝ) ≤ R := by exact_mod_cast hρR
  have hProd : (ρ : ℝ) * (M + 1) ≤ 1 := by
    apply (le_div_iff₀ (by positivity : 0 < M + 1)).mp
    exact hρT
  have hρM : (ρ : ℝ) * M ≤ 1 := by nlinarith only [hProd, hρpos]
  have hρOne : (ρ : ℝ) ≤ 1 := by nlinarith only [hProd, mul_nonneg hρpos.le hM.le]
  have hρSq : (ρ : ℝ) ^ 2 * M ≤ 1 := calc
    _ = (ρ : ℝ) * ((ρ : ℝ) * M) := by ring
    _ ≤ (ρ : ℝ) * 1 := mul_le_mul_of_nonneg_left hρM hρpos.le
    _ ≤ 1 := by simpa only [mul_one] using hρOne
  refine ⟨ρ, hρ, (ENNReal.coe_le_coe.mpr hρR).trans_lt hRr, ?_⟩
  intro n
  have hCoeff : ‖p.coeff n‖ = ‖p n‖ := FormalMultilinearSeries.norm_apply_eq_norm_coef.symm
  have hScaled : ‖p.coeff n‖ * (ρ : ℝ) ^ n ≤ M :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hρpos.le hρR' n)
      (norm_nonneg (p.coeff n))).trans (by rw [hCoeff]; exact hBound n)
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hρpos.le, pow_add]
  calc
    _ = (ρ : ℝ) ^ 2 * (‖p.coeff n‖ * (ρ : ℝ) ^ n) := by ring
    _ ≤ (ρ : ℝ) ^ 2 * M := mul_le_mul_of_nonneg_left hScaled (sq_nonneg _)
    _ ≤ 1 := hρSq
    _ ≤ 2 := by norm_num

set_option maxHeartbeats 1500000 in
/-- Solve the original holomorphic equation on a disk about the
initial point, with both initial data in the original variable. -/
theorem exists_analytic_solution {q : ℂ → ℂ} {p : FormalMultilinearSeries ℂ ℂ ℂ}
    {v₀ : ℂ} {r : ℝ≥0∞} (h : HasFPowerSeriesOnBall q p v₀ r) (c₀ c₁ : ℂ) :
    ∃ ρ : ℝ≥0, 0 < ρ ∧ ∃ Y : ℂ → ℂ,
      AnalyticOnNhd ℂ Y (Metric.ball v₀ (ρ : ℝ)) ∧
      Y v₀ = c₀ ∧ deriv Y v₀ = c₁ ∧
      ∀ v ∈ Metric.ball v₀ (ρ : ℝ), deriv (deriv Y) v = q v * Y v := by
  obtain ⟨ρ, hρ, hρr, hCoeff⟩ := exists_coefficient_scale h
  have hρpos : (0 : ℝ) < ρ := by exact_mod_cast hρ
  let b : ℂ := (ρ : ℝ)
  have hb : b ≠ 0 := by
    change (((ρ : ℝ) : ℂ) ≠ 0)
    exact Complex.ofReal_ne_zero.mpr hρpos.ne'
  have hbNorm : ‖b‖ = (ρ : ℝ) := by
    change ‖((ρ : ℝ) : ℂ)‖ = (ρ : ℝ)
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hρpos.le]
  let d := b⁻¹
  let a := fun n => b ^ (n + 2) * p.coeff n
  let P : ℂ → ℂ := FormalMultilinearSeries.ofScalarsSum (solutionCoefficients a c₀ (b * c₁))
  let C := max ‖c₀‖ ‖b * c₁‖
  have hP : AnalyticOnNhd ℂ P (Metric.eball 0 1) :=
    solution_series_analytic a c₀ (b * c₁) C hCoeff (le_max_left _ _) (le_max_right _ _)
  obtain ⟨hP₀, hP₁, hP₂⟩ : P 0 = c₀ ∧ deriv P 0 = b * c₁ ∧
      (∀ z ∈ Metric.eball 0 1, deriv (deriv P) z =
        FormalMultilinearSeries.ofScalarsSum a z * P z) :=
    solution_series_ode a c₀ (b * c₁) C hCoeff (le_max_left _ _) (le_max_right _ _)
  let s := fun v : ℂ => d * (v - v₀)
  let Y := P ∘ s
  have hs₀ : s v₀ = 0 := by simp [s]
  have hsDeriv (v : ℂ) : HasDerivAt s d v := by
    simpa [s] using (((hasDerivAt_id v).sub_const v₀).const_mul d)
  have hsMem {v : ℂ} (hv : v ∈ Metric.ball v₀ (ρ : ℝ)) : s v ∈ Metric.eball 0 1 := by
    rw [← ENNReal.coe_one, Metric.eball_coe, NNReal.coe_one, Metric.mem_ball, dist_zero_right]
    change ‖b⁻¹ * (v - v₀)‖ < 1
    rw [norm_mul, norm_inv, hbNorm, ← div_eq_inv_mul, div_lt_iff₀ hρpos, one_mul]
    simpa only [Metric.mem_ball, dist_eq_norm] using hv
  have hY₁ {v : ℂ} (hv : v ∈ Metric.ball v₀ (ρ : ℝ)) :
      HasDerivAt Y (deriv P (s v) * d) v :=
    (hP (s v) (hsMem hv)).differentiableAt.hasDerivAt.comp v (hsDeriv v)
  refine ⟨ρ, hρ, Y, ?_, ?_, ?_, ?_⟩
  · intro v hv
    have hs : AnalyticAt ℂ s v := by
      change AnalyticAt ℂ (fun w : ℂ => d * (w - v₀)) v
      exact analyticAt_const.mul (analyticAt_id.sub analyticAt_const)
    exact (hP (s v) (hsMem hv)).comp hs
  · change P (s v₀) = c₀
    rw [hs₀, hP₀]
  · have hv₀ : v₀ ∈ Metric.ball v₀ (ρ : ℝ) := Metric.mem_ball_self hρpos
    rw [(hY₁ hv₀).deriv, hs₀, hP₁]
    change (b * c₁) * b⁻¹ = c₁
    rw [mul_comm b c₁, mul_assoc, mul_inv_cancel₀ hb, mul_one]
  · intro v hv
    have hDerivEq : deriv Y =ᶠ[𝓝 v] fun w => deriv P (s w) * d := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hv] with w hw using (hY₁ hw).deriv
    have hDerivP := (hP (s v) (hsMem hv)).deriv.differentiableAt.hasDerivAt
    have hY₂ : deriv (deriv Y) v = deriv (deriv P) (s v) * d * d :=
      (((hDerivP.comp v (hsDeriv v)).mul_const d).congr_of_eventuallyEq hDerivEq).deriv
    have hUndo : b * s v = v - v₀ := by
      change b * (b⁻¹ * (v - v₀)) = v - v₀
      rw [← mul_assoc, mul_inv_cancel₀ hb, one_mul]
    have hInput : b * s v ∈ Metric.eball (0 : ℂ) r := by
      have hSmall : b * s v ∈ Metric.eball (0 : ℂ) (ρ : ℝ≥0∞) := by
        rw [hUndo, Metric.eball_coe, Metric.mem_ball, dist_zero_right]
        simpa only [Metric.mem_ball, dist_eq_norm] using hv
      exact lt_trans hSmall hρr
    have hRescale := rescaled_coefficient_sum h b (s v) hInput
    change FormalMultilinearSeries.ofScalarsSum a (s v) = b ^ 2 * q (v₀ + b * s v)
      at hRescale
    rw [hUndo, show v₀ + (v - v₀) = v by ring] at hRescale
    rw [hY₂, hP₂ (s v) (hsMem hv), hRescale]
    change ((b ^ 2 * q v * P (s v)) * b⁻¹) * b⁻¹ = q v * P (s v)
    field_simp [hb] <;> ring

end Bolza.NativeMemberAnalyticODE

#print axioms Bolza.NativeMemberAnalyticODE.solutionCoefficients
#print axioms Bolza.NativeMemberAnalyticODE.norm_solutionCoefficients_le
#print axioms Bolza.NativeMemberAnalyticODE.solution_series_analytic
#print axioms Bolza.NativeMemberAnalyticODE.solution_series_ode
#print axioms Bolza.NativeMemberAnalyticODE.rescaled_coefficient_sum
#print axioms Bolza.NativeMemberAnalyticODE.exists_coefficient_scale
#print axioms Bolza.NativeMemberAnalyticODE.exists_analytic_solution
