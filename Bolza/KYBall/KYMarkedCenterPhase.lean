/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.RealDeriv

/-! The phase of the marked center is fixed by the positive real ray. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.KYBall.KYMarkedCenterPhase

open Complex Filter Set Topology

/-- If the square of the ramified chart coordinate is positive real on
the marked ray, the square of its slope is its squared norm.
The conclusion is independent of the sign of the ramified coordinate. -/
theorem slope_sq_eq_normSq {f : ℂ → ℂ} {m : ℂ} (hf : HasDerivAt f m 0) (hf₀ : f 0 = 0)
    (hRay : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
      ∃ x : ℝ, 0 < x ∧ f (t : ℂ) ^ 2 = (x : ℂ)) :
    m ^ 2 = (normSq m : ℂ) := by
  let q : ℝ → ℂ := fun t => (f (t : ℂ) / (t : ℂ)) ^ 2
  have hReal : HasDerivAt (fun t : ℝ => f (t : ℂ)) m 0 := by
    have h : HasDerivAt f m ((0 : ℝ) : ℂ) := by simpa using hf
    exact h.comp_ofReal
  have hSlope : Tendsto (fun t : ℝ => f (t : ℂ) / (t : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝 m) := by
    have h := hReal.tendsto_slope.mono_left (nhdsGT_le_nhdsNE (0 : ℝ))
    have he : slope (fun t : ℝ => f (t : ℂ)) 0 = fun t : ℝ => f (t : ℂ) / (t : ℂ) := by
      funext t
      rw [slope_def_module]
      simp only [sub_zero, Complex.ofReal_zero, hf₀, Complex.real_smul,
        Complex.ofReal_inv, div_eq_mul_inv, mul_comm]
    rwa [he] at h
  have hLimit : Tendsto q (𝓝[>] (0 : ℝ)) (𝓝 (m ^ 2)) := hSlope.pow 2
  let cone : Set ℂ := {z | 0 ≤ z.re ∧ z.im = 0}
  have hClosed : IsClosed cone :=
    (isClosed_le continuous_const continuous_re).inter (isClosed_eq continuous_im continuous_const)
  have hCone : ∀ᶠ t in 𝓝[>] (0 : ℝ), q t ∈ cone := by
    filter_upwards [hRay] with t ht
    obtain ⟨x, hx, hfx⟩ := ht
    have he : q t = ((x / t ^ 2 : ℝ) : ℂ) := by
      change (f (t : ℂ) / (t : ℂ)) ^ 2 = _
      rw [div_pow, hfx, ofReal_div, ofReal_pow]
    rw [he]
    exact ⟨div_nonneg hx.le (sq_nonneg _), ofReal_im _⟩
  letI : NeBot (𝓝[>] (0 : ℝ)) := nhdsWithin_Ioi_neBot le_rfl
  have h := hClosed.mem_of_tendsto hLimit hCone
  change 0 ≤ (m ^ 2).re ∧ (m ^ 2).im = 0 at h
  have hVal : m ^ 2 = (((m ^ 2).re : ℝ) : ℂ) := by
    apply Complex.ext
    · simp
    · simpa only [ofReal_im] using h.2
  have hNorm : normSq m = (m ^ 2).re := calc
    normSq m = ‖m ^ 2‖ := by rw [normSq_eq_norm_sq, norm_pow]
    _ = ‖(((m ^ 2).re : ℝ) : ℂ)‖ := congrArg norm hVal
    _ = (m ^ 2).re := by rw [norm_real, Real.norm_eq_abs, abs_of_nonneg h.1]
  exact hVal.trans (congrArg Complex.ofReal hNorm.symm)

end Bolza.KYBall.KYMarkedCenterPhase

#print axioms Bolza.KYBall.KYMarkedCenterPhase.slope_sq_eq_normSq
