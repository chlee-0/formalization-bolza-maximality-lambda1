/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.KleinDiskCoframe
import Bolza.T3QuadraticDictionary

/-! Algebra of the full disk coframe and the selected graph coframe. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.KYBall.KleinDiskCoframeTransport

open Complex
open scoped ComplexConjugate

/-- The disk-to-graph transition acts on covectors by the inverse phase. -/
def phase (m : ℂ) : ℂ := conj m / (‖m‖ : ℂ)

theorem phase_unit {m : ℂ} (hm : m ≠ 0) : normSq (phase m) = 1 := by
  have hn : ‖m‖ ≠ 0 := norm_ne_zero_iff.mpr hm
  rw [phase, normSq_div, normSq_conj, normSq_eq_norm_sq m, normSq_ofReal]
  simpa only [pow_two] using div_self (pow_ne_zero 2 hn)

private theorem normalized_scale {rho s : ℝ} {m : ℂ} (hrho : 0 < rho) (hs : 0 < s)
    (hmetric : rho * normSq m * s ^ 2 = 1) : Real.sqrt rho * ‖m‖ * s = 1 := by
  have hsq : (Real.sqrt rho * ‖m‖ * s) ^ 2 = (1 : ℝ) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hrho.le, ← normSq_eq_norm_sq, hmetric, one_pow]
  exact (sq_eq_sq₀ (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) hs.le)
    zero_le_one).mp hsq

/-- Express a classical gradient in the full disk coframe. The differential
of the graph coordinate is multiplication by `m`, and the pointwise metric
identity relates the graph density `rho` to the disk radius factor `s`. -/
theorem graph_halfGradient (rho s : ℝ) (m w : ℂ) (a b : ℝ)
    (hrho : 0 < rho) (hs : 0 < s) (hm : m ≠ 0)
    (hmetric : rho * normSq m * s ^ 2 = 1)
    (ha : a = rho * (w.re * m.re + w.im * m.im))
    (hb : b = rho * (w.re * (m * I).re + w.im * (m * I).im)) :
    ((Real.sqrt rho / 2 : ℝ) : ℂ) * conj w =
      ((s : ℂ) * ((a : ℂ) - I * (b : ℂ)) / 2) * phase m := by
  have hDeriv : (a : ℂ) - I * (b : ℂ) = (rho : ℂ) * m * conj w := by
    rw [ha, hb]
    apply Complex.ext <;>
      simp only [ofReal_mul, ofReal_add, Complex.mul_re, Complex.mul_im, Complex.add_re,
        Complex.add_im, Complex.sub_re,
        Complex.sub_im, ofReal_re, ofReal_im, I_re, I_im, conj_re, conj_im,
        mul_zero, zero_mul, mul_one, one_mul, sub_zero, zero_sub, add_zero, zero_add] <;> ring
  have hScale := congrArg (fun x : ℝ => (x : ℂ)) (normalized_scale hrho hs hmetric)
  simp only [Complex.ofReal_mul, Complex.ofReal_one] at hScale
  have hRho : ((Real.sqrt rho : ℝ) : ℂ) ^ 2 = (rho : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt hrho.le]
  have hNorm : (‖m‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_ne_zero_iff.mpr hm)
  have hProduct : m * conj m = (‖m‖ : ℂ) ^ 2 := by
    rw [mul_comm, ← normSq_eq_conj_mul_self, normSq_eq_norm_sq, Complex.ofReal_pow]
  calc
    _ = (Real.sqrt rho : ℂ) * conj w / 2 := by push_cast; ring
    _ = ((s : ℂ) * ((rho : ℂ) * m * conj w) / 2) * phase m := by
      unfold phase
      have he : ((s : ℂ) * ((rho : ℂ) * m * conj w) / 2) * (conj m / (‖m‖ : ℂ)) =
          (s : ℂ) * (rho : ℂ) * (‖m‖ : ℂ) * conj w / 2 := by
        calc
          _ = ((s : ℂ) * (rho : ℂ) * conj w / 2) * (m * conj m / (‖m‖ : ℂ)) := by ring
          _ = _ := by rw [hProduct, pow_two, mul_div_cancel_right₀ _ hNorm]; ring
      rw [he, ← hRho]
      linear_combination -((Real.sqrt rho : ℂ) * conj w / 2) * hScale
    _ = _ := by rw [hDeriv]

/-- The inverse-square phase sends the disk Beltrami coefficient to the
same graph coefficient as the pointwise metric identity. -/
theorem graph_beltrami (rho s : ℝ) (m q : ℂ) (hrho : 0 < rho) (hm : m ≠ 0)
    (hmetric : rho * normSq m * s ^ 2 = 1) :
    conj q / (rho : ℂ) = ((s : ℂ) ^ 2 * conj (m ^ 2 * q)) * (conj (phase m)) ^ 2 := by
  have hRho : (rho : ℂ) ≠ 0 := by exact_mod_cast hrho.ne'
  have hNorm : (‖m‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_ne_zero_iff.mpr hm)
  have hSq : conj m * m = (‖m‖ : ℂ) ^ 2 := by
    rw [← normSq_eq_conj_mul_self, normSq_eq_norm_sq, Complex.ofReal_pow]
  have he := congrArg (fun a : ℝ => (a : ℂ)) hmetric
  simp only [ofReal_mul, normSq_eq_norm_sq, ofReal_pow, ofReal_one] at he
  have hPhase : conj (phase m) = m / (‖m‖ : ℂ) := by
    simp only [phase, map_div₀, conj_conj, Complex.conj_ofReal]
  rw [hPhase, map_mul, map_pow]
  calc
    _ = ((s : ℂ) ^ 2 * conj q) * (‖m‖ : ℂ) ^ 2 := by
      field_simp [hRho]
      linear_combination -(conj q) * he
    _ = ((s : ℂ) ^ 2 * conj q) * ((conj m * m) ^ 2 / (‖m‖ : ℂ) ^ 2) := by
      rw [hSq]
      field_simp [hNorm] <;> ring
    _ = _ := by
      rw [div_pow, mul_pow]
      ring

/-- The three graph combinations use the KY signs
`(1-z², i(1+z²), -2z)`. The factor `1/(4C)` is separate from WP normalization. -/
theorem worker_graph_polynomial (C z dz : ℂ) (i : Fin 3) :
    let L₀ := dz ^ 2 / (4 * C * z * (1 - z ^ 4))
    let L₂ := z * L₀
    let L₄ := z ^ 2 * L₀
    ![-L₀ + L₄, -I * (L₀ + L₄), 2 * L₂] i =
      (T3Corrector.dt i : ℂ) * T3QuadraticDictionary.polynomial i z * dz ^ 2 /
        (4 * C * (z ^ 5 - z)) := by
  intro L₀ L₂ L₄
  have he : 4 * C * z * (1 - z ^ 4) = -(4 * C * (z ^ 5 - z)) := by ring
  have hL : L₀ = -(dz ^ 2 / (4 * C * (z ^ 5 - z))) := by
    dsimp only [L₀]
    rw [he, div_neg]
  fin_cases i <;>
    simp [T3QuadraticDictionary.polynomial, T3Corrector.dt, L₂, L₄, hL, div_eq_mul_inv] <;> ring

end Bolza.KYBall.KleinDiskCoframeTransport

#print axioms Bolza.KYBall.KleinDiskCoframeTransport.phase_unit
#print axioms Bolza.KYBall.KleinDiskCoframeTransport.graph_halfGradient
#print axioms Bolza.KYBall.KleinDiskCoframeTransport.graph_beltrami
#print axioms Bolza.KYBall.KleinDiskCoframeTransport.worker_graph_polynomial
