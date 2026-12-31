/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.Straightening.CrosscutChords

open Set

private theorem imag_div_ne_zero (u v : ℂ) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hne : v ≠ u) (hneg : v ≠ -u) : (u⁻¹ * v).im ≠ 0 := by
  intro h
  let w := u⁻¹ * v
  have hwi : w.im = 0 := h
  have hw : w = (w.re : ℂ) := Complex.ext (by simp) (by rw [Complex.ofReal_im]; exact hwi)
  have hn : ‖w‖ = 1 := by simp [w, norm_mul, norm_inv, hu, hv]
  have hreal : |w.re| = 1 := by
    calc
      |w.re| = ‖(w.re : ℂ)‖ := by rw [Complex.norm_real, Real.norm_eq_abs]
      _ = ‖w‖ := congrArg norm hw.symm
      _ = 1 := hn
  have hune : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; exact one_ne_zero)
  have huv : u * w = v := by simp [w, ← mul_assoc, hune]
  rcases le_total 0 w.re with hr | hr
  · rw [abs_of_nonneg hr] at hreal
    have hw₁ : w = 1 := hw.trans (by rw [hreal, Complex.ofReal_one])
    rw [hw₁, mul_one] at huv
    exact hne huv.symm
  · rw [abs_of_nonpos hr] at hreal
    have hminus : w.re = -1 := by linarith
    have hw₁ : w = -1 := hw.trans (by rw [hminus]; simp)
    rw [hw₁, mul_neg, mul_one] at huv
    exact hneg huv.symm

/-- The chord difference in two distinct diameter directions is an invertible
real linear map. -/
theorem exists_chord_equiv (u v : ℂ) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hne : v ≠ u) (hneg : v ≠ -u) :
    ∃ e : (ℝ × ℝ) ≃L[ℝ] ℂ, ∀ s t : ℝ, e (s, t) = s • u - t • v := by
  let f : (ℝ × ℝ) →ₗ[ℝ] ℂ :=
    (LinearMap.smulRight (LinearMap.fst ℝ ℝ ℝ) u) -
      (LinearMap.smulRight (LinearMap.snd ℝ ℝ ℝ) v)
  have hune : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; exact one_ne_zero)
  have hinj : Function.Injective f := by
    intro p q he
    change p.1 • u - p.2 • v = q.1 • u - q.2 • v at he
    have h := congrArg (fun z : ℂ => u⁻¹ * z) he
    simp only [mul_sub, Algebra.mul_smul_comm, inv_mul_cancel₀ hune] at h
    let w := u⁻¹ * v
    change p.1 • (1 : ℂ) - p.2 • w = q.1 • (1 : ℂ) - q.2 • w at h
    have hi : -(p.2 * w.im) = -(q.2 * w.im) := by
      simpa only [Complex.sub_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_im,
        Complex.ofReal_re, Complex.one_im, mul_zero, zero_mul, add_zero, zero_sub]
        using congrArg Complex.im h
    have h₂ : p.2 = q.2 := (mul_right_cancel₀ (imag_div_ne_zero u v hu hv hne hneg))
      (neg_injective hi)
    rw [h₂, sub_left_inj, Complex.real_smul, Complex.real_smul] at he
    exact Prod.ext (Complex.ofReal_injective (mul_left_injective₀ hune he)) h₂
  have hdim : Module.finrank ℝ (ℝ × ℝ) = Module.finrank ℝ ℂ := by
    rw [Module.finrank_prod, Module.finrank_self, Complex.finrank_real_complex]
  exact ⟨(f.linearEquivOfInjective hinj hdim).toContinuousLinearEquiv, fun _ _ => rfl⟩

/-- Reversing the unit direction does not change the open diameter. -/
theorem neg_diameter (u : ℂ) :
    (fun r : ℝ => (-u) * (r : ℂ)) '' Ioo (-1 : ℝ) 1 =
      (fun r : ℝ => u * (r : ℂ)) '' Ioo (-1 : ℝ) 1 := by
  ext z
  constructor
  · rintro ⟨r, hr, rfl⟩
    exact ⟨-r, ⟨by linarith [hr.2], by linarith [hr.1]⟩, by simp⟩
  · rintro ⟨r, hr, rfl⟩
    exact ⟨-r, ⟨by linarith [hr.2], by linarith [hr.1]⟩, by simp⟩

end Bolza.PaperSkeleton.Straightening.CrosscutChords
