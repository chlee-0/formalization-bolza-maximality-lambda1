/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.IntegratedChart.TrialSlices.TrialPolynomials

/-! Hermitian bounds for the complex trial polynomials and their gradients. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.IntegratedChart.TrialSlices.PolynomialBounds

open LengthMap Complex Polynomial Reference Seam TrialPolynomials

section
variable {R : ℝ} {z : C2}
theorem parts (hR : 0 ≤ R) (hz : nsq z ≤ R ^ 2) : 0 ≤ ‖z.1‖ ∧ 0 ≤ ‖z.2‖ ∧ ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 ≤ R ^ 2 ∧ ‖z.1‖ ≤ R ∧ ‖z.2‖ ≤ R := by
  have h : ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 ≤ R ^ 2 := hz
  exact ⟨norm_nonneg _, norm_nonneg _, h, (abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg ‖z.2‖]) hR).2, (abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg ‖z.1‖]) hR).2⟩

theorem lP (hR : 0 ≤ R) : pP.Le R (R + R ^ 2 / 2 + 27 / 32 * R ^ 4) (1 + (R + 3.4 * R ^ 3)) := by
  refine ⟨by positivity, fun z hz => ?_, fun z hz => ?_⟩ <;> obtain ⟨a0, b0, h, a1, b1⟩ := parts hR hz
  · have e : pP.F z = -z.2 + (1 / 2 * z.2 ^ 2 + 3 / 4 * z.2 ^ 2 * (z.2 ^ 2 + 3 * z.1 ^ 2)) := by simp only [pP, Pol.sc, Pol.add, Pol.mul, Pol.X, Pol.Y]; push_cast; ring
    have n : ‖z.2 ^ 2 + 3 * z.1 ^ 2‖ ≤ ‖z.2‖ ^ 2 + 3 * ‖z.1‖ ^ 2 := (norm_add_le _ _).trans_eq (by simp)
    have n3 : ‖(3 / 4 : ℂ) * z.2 ^ 2 * (z.2 ^ 2 + 3 * z.1 ^ 2)‖ ≤ 3 / 4 * ‖z.2‖ ^ 2 * (‖z.2‖ ^ 2 + 3 * ‖z.1‖ ^ 2) := by
      rw [norm_mul]; exact mul_le_mul (le_of_eq (by simp)) n (norm_nonneg _) (by positivity)
    have n2 : ‖(1 / 2 : ℂ) * z.2 ^ 2‖ = 1 / 2 * ‖z.2‖ ^ 2 := by simp
    rw [e]; refine (norm_add_le _ _).trans ?_
    have := norm_add_le ((1 / 2 : ℂ) * z.2 ^ 2) (3 / 4 * z.2 ^ 2 * (z.2 ^ 2 + 3 * z.1 ^ 2))
    rw [norm_neg]
    generalize ‖z.1‖ = a at *; generalize ‖z.2‖ = b at *
    have q := pow_le_pow_left₀ (by positivity : 0 ≤ a ^ 2 + b ^ 2) h 2
    nlinarith [sq_nonneg (3 * a ^ 2 - b ^ 2), sq_nonneg a]
  · have e : pP.G z = (0, -1) + ((0, z.2) + (9 / 2 * z.1 * z.2 ^ 2, 3 * z.2 ^ 3 + 9 / 2 * z.1 ^ 2 * z.2)) := by
      simp only [pP, Pol.sc, Pol.add, Pol.mul, Pol.X, Pol.Y]; ext <;> simp <;> ring
    rw [e]
    refine nsq_add zero_le_one (by positivity) (by simp [nsq]) (nsq_add hR (by positivity) (by simp only [nsq, norm_zero]; nlinarith [sq_nonneg ‖z.1‖]) ?_)
    refine (nsq_pair (p := 9 / 2 * ‖z.1‖ * ‖z.2‖ ^ 2) (q := 3 * ‖z.2‖ ^ 3 + 9 / 2 * ‖z.1‖ ^ 2 * ‖z.2‖) (le_of_eq (by simp)) ((norm_add_le _ _).trans_eq (by simp))).trans ?_
    generalize ‖z.1‖ = a at *; generalize ‖z.2‖ = b at *
    have q := pow_le_pow_left₀ (by positivity : 0 ≤ a ^ 2 + b ^ 2) h 3
    have k : ∀ A B : ℝ, 0 ≤ A → 0 ≤ B → 81 / 4 * A * B ^ 2 + B * (3 * B + 9 / 2 * A) ^ 2 ≤ 11.56 * (A + B) ^ 3 := fun A B hA hB => by
      nlinarith [mul_nonneg hB (sq_nonneg (6.4 * B - 16.1 * A)), mul_nonneg hA (sq_nonneg (B - 3 * A)), pow_nonneg hA 3, mul_nonneg (sq_nonneg A) hB]
    have := k (a ^ 2) (b ^ 2) (sq_nonneg a) (sq_nonneg b)
    nlinarith

theorem lQ (hR : 0 ≤ R) : pQ.Le R (3 / 4 * R + 3 / 4 * R ^ 2 + 2 * R ^ 3) (3 / 4 + (3 / 2 * R + 6 * R ^ 2)) := by
  refine ⟨by positivity, fun z hz => ?_, fun z hz => ?_⟩ <;> obtain ⟨a0, b0, h, a1, b1⟩ := parts hR hz
  · have e : pQ.F z = 3 / 2 * z.1 * z.2 + (-(3 / 4 * z.1) + 2 * z.1 ^ 3) := by simp only [pQ, Pol.sc, Pol.add, Pol.mul, Pol.X, Pol.Y, Pol.cst]; push_cast; ring
    have n1 : ‖(3 / 2 : ℂ) * z.1 * z.2‖ = 3 / 2 * ‖z.1‖ * ‖z.2‖ := by simp
    have n2 : ‖-((3 / 4 : ℂ) * z.1)‖ = 3 / 4 * ‖z.1‖ := by rw [norm_neg]; simp
    have n3 : ‖(2 : ℂ) * z.1 ^ 3‖ = 2 * ‖z.1‖ ^ 3 := by simp
    rw [e]; refine (norm_add_le _ _).trans ?_
    have := norm_add_le (-((3 / 4 : ℂ) * z.1)) (2 * z.1 ^ 3)
    have c := pow_le_pow_left₀ a0 a1 3
    rw [n2, n3] at this; rw [n1]
    nlinarith [sq_nonneg (‖z.1‖ - ‖z.2‖)]
  · have e : pQ.G z = (-(3 / 4), 0) + ((3 / 2 * z.2, 3 / 2 * z.1) + (6 * z.1 ^ 2, 0)) := by
      simp only [pQ, Pol.sc, Pol.add, Pol.mul, Pol.X, Pol.Y, Pol.cst]; ext <;> simp <;> ring
    rw [e]
    refine nsq_add (by norm_num) (by positivity) ((nsq_pair (p := 3 / 4) (q := 0) (le_of_eq (by rw [norm_neg]; norm_num)) (by simp)).trans (by norm_num)) (nsq_add (by positivity) (by positivity) ?_ ?_)
    · refine (nsq_pair (p := 3 / 2 * ‖z.2‖) (q := 3 / 2 * ‖z.1‖) (le_of_eq (by simp)) (le_of_eq (by simp))).trans ?_
      nlinarith
    · refine (nsq_pair (p := 6 * ‖z.1‖ ^ 2) (q := 0) (le_of_eq (by simp)) (by simp)).trans ?_
      have := pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ a0 a1 2) 2; nlinarith

theorem lT (hR : 0 ≤ R) : pT.Le R (5 / 16 * (1 + R + 2 * R ^ 2 + 2 * R ^ 3)) (5 / 16 + (5 / 4 * R + 15 / 8 * R ^ 2)) := by
  refine ⟨by positivity, fun z hz => ?_, fun z hz => ?_⟩ <;> obtain ⟨a0, b0, h, a1, b1⟩ := parts hR hz
  · have e : pT.F z = 5 / 16 * (1 + (-z.2 + ((2 * z.2 ^ 2 + -z.1 ^ 2) + -(2 * z.2 * (z.1 ^ 2 + z.2 ^ 2))))) := by simp only [pT, Pol.sc, Pol.add, Pol.mul, Pol.X, Pol.Y, Pol.cst]; push_cast; ring
    have n3 : ‖(2 : ℂ) * z.2 ^ 2 + -z.1 ^ 2‖ ≤ 2 * ‖z.2‖ ^ 2 + ‖z.1‖ ^ 2 := (norm_add_le _ _).trans_eq (by rw [norm_neg]; simp)
    have n4 : ‖(2 : ℂ) * z.2 * (z.1 ^ 2 + z.2 ^ 2)‖ ≤ 2 * R * R ^ 2 := by
      rw [norm_mul]; refine mul_le_mul ((le_of_eq (by simp)).trans (mul_le_mul_of_nonneg_left b1 two_pos.le)) ((norm_add_le _ _).trans ?_) (norm_nonneg _) (by positivity)
      rw [norm_pow, norm_pow]; exact h
    have m1 := norm_add_le (1 : ℂ) (-z.2 + ((2 * z.2 ^ 2 + -z.1 ^ 2) + -(2 * z.2 * (z.1 ^ 2 + z.2 ^ 2))))
    have m2 := norm_add_le (-z.2) ((2 * z.2 ^ 2 + -z.1 ^ 2) + -(2 * z.2 * (z.1 ^ 2 + z.2 ^ 2)))
    have m3 := norm_add_le ((2 : ℂ) * z.2 ^ 2 + -z.1 ^ 2) (-(2 * z.2 * (z.1 ^ 2 + z.2 ^ 2)))
    rw [norm_one] at m1; rw [norm_neg] at m2 m3
    rw [e, norm_mul, show ‖(5 / 16 : ℂ)‖ = 5 / 16 by simp]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    nlinarith
  · have e : pT.G z = (0, -(5 / 16)) + ((-(5 / 8 * z.1), 5 / 4 * z.2) + (-(5 / 4 * z.1 * z.2), -(5 / 8 * z.1 ^ 2 + 15 / 8 * z.2 ^ 2))) := by
      simp only [pT, Pol.sc, Pol.add, Pol.mul, Pol.X, Pol.Y, Pol.cst]; ext <;> simp <;> ring
    rw [e]
    refine nsq_add (by norm_num) (by positivity) ((nsq_pair (p := 0) (q := 5 / 16) (by simp) (le_of_eq (by rw [norm_neg]; norm_num))).trans (by norm_num)) (nsq_add (by positivity) (by positivity) ?_ ?_)
    · refine (nsq_pair (p := 5 / 8 * ‖z.1‖) (q := 5 / 4 * ‖z.2‖) (le_of_eq (by rw [norm_neg]; simp)) (le_of_eq (by simp))).trans ?_
      nlinarith
    · refine (nsq_pair (p := 5 / 4 * ‖z.1‖ * ‖z.2‖) (q := 5 / 8 * ‖z.1‖ ^ 2 + 15 / 8 * ‖z.2‖ ^ 2) (le_of_eq (by rw [norm_neg]; simp)) (by rw [norm_neg]; exact (norm_add_le _ _).trans_eq (by simp))).trans ?_
      have q := pow_le_pow_left₀ (by positivity) h 2
      nlinarith [sq_nonneg (‖z.1‖ ^ 2), mul_nonneg (sq_nonneg ‖z.1‖) (sq_nonneg ‖z.2‖)]

theorem lS (hR : 0 ≤ R) : (pS rs ry).Le R (1.4418 + (1.9289 * R ^ 2 + 1.2145 * R ^ 3)) (3.8578 * R + 3.6434 * R ^ 2) := by
  obtain ⟨s0, s1⟩ := rs_le; obtain ⟨r0, r1⟩ := ry_le
  generalize rs = σ at *; generalize ry = ρ at *
  have r2 : ρ ^ 2 ≤ 0.56912 := by nlinarith
  have r3 : ρ ^ 3 ≤ 0.42935 := (pow_le_pow_left₀ r0 r1 3).trans (by norm_num)
  have k1 : σ ^ 3 ≤ 1.4418 := (pow_le_pow_left₀ s0 s1 3).trans (by norm_num)
  have k2 : σ * ρ ^ 2 ≤ 0.64294 := (mul_le_mul s1 r2 (sq_nonneg _) (by norm_num)).trans (by norm_num)
  have k0 : 0 ≤ σ * ρ ^ 2 := by positivity
  have q0 : 0 ≤ ρ ^ 3 := by positivity
  refine ⟨by positivity, fun z hz => ?_, fun z hz => ?_⟩ <;> obtain ⟨a0, b0, h, a1, b1⟩ := parts hR hz
  · have e : (pS σ ρ).F z = (σ ^ 3 : ℝ) + ((-(3 * (σ * ρ ^ 2)) : ℝ) * (z.1 ^ 2 + z.2 ^ 2) + (-(2 * ρ ^ 3) : ℝ) * (z.2 * (z.2 ^ 2 + -(3 * z.1 ^ 2)))) := by
      simp only [pS, Pol.sc, Pol.add, Pol.mul, Pol.X, Pol.Y, Pol.cst]; push_cast; ring
    have n1 : ‖((σ ^ 3 : ℝ) : ℂ)‖ ≤ 1.4418 := by rw [norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]; exact k1
    have n2 : ‖((-(3 * (σ * ρ ^ 2)) : ℝ) : ℂ) * (z.1 ^ 2 + z.2 ^ 2)‖ ≤ 1.9289 * R ^ 2 := by
      rw [norm_mul, norm_real, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by positivity)]
      exact mul_le_mul (by linarith) ((norm_add_le _ _).trans (by rw [norm_pow, norm_pow]; exact h)) (norm_nonneg _) (by norm_num)
    have n3 : ‖z.2 * (z.2 ^ 2 + -(3 * z.1 ^ 2))‖ ≤ 1.4143 * R ^ 3 := by
      have u : ‖z.2 ^ 2 + -(3 * z.1 ^ 2)‖ ≤ ‖z.2‖ ^ 2 + 3 * ‖z.1‖ ^ 2 := (norm_add_le _ _).trans_eq (by rw [norm_neg]; simp)
      rw [norm_mul]; refine (mul_le_mul_of_nonneg_left u b0).trans ((abs_le_of_sq_le_sq' ?_ (by positivity)).2)
      generalize ‖z.1‖ = a at *; generalize ‖z.2‖ = b at *
      have q := pow_le_pow_left₀ (by positivity : 0 ≤ a ^ 2 + b ^ 2) h 3
      have t : (b * (b ^ 2 + 3 * a ^ 2)) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) ^ 3 := by
        have := mul_nonneg (sq_nonneg (a ^ 2 - b ^ 2)) (by positivity : 0 ≤ 2 * a ^ 2 + b ^ 2); nlinarith
      have : 0 ≤ (R ^ 2) ^ 3 := by positivity
      calc _ ≤ 2 * (R ^ 2) ^ 3 := by linarith
        _ ≤ 1.4143 ^ 2 * (R ^ 2) ^ 3 := mul_le_mul_of_nonneg_right (by norm_num) this
        _ = _ := by ring
    have n4 : ‖((-(2 * ρ ^ 3) : ℝ) : ℂ) * (z.2 * (z.2 ^ 2 + -(3 * z.1 ^ 2)))‖ ≤ 1.2145 * R ^ 3 := by
      rw [norm_mul, norm_real, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by positivity)]
      have p : 0 ≤ R ^ 3 := by positivity
      calc _ ≤ 0.8587 * (1.4143 * R ^ 3) := mul_le_mul (by linarith) n3 (norm_nonneg _) (by norm_num)
        _ ≤ _ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (by norm_num) p
    rw [e]; exact (norm_add_le _ _).trans (add_le_add n1 ((norm_add_le _ _).trans (add_le_add n2 n4)))
  · have e : (pS σ ρ).G z = (((-(6 * (σ * ρ ^ 2)) : ℝ) : ℂ) * z.1, ((-(6 * (σ * ρ ^ 2)) : ℝ) : ℂ) * z.2) + (((6 * ρ ^ 3 : ℝ) : ℂ) * (2 * z.1 * z.2, z.1 ^ 2 + -z.2 ^ 2).1, ((6 * ρ ^ 3 : ℝ) : ℂ) * (2 * z.1 * z.2, z.1 ^ 2 + -z.2 ^ 2).2) := by
      simp only [pS, Pol.sc, Pol.add, Pol.mul, Pol.X, Pol.Y, Pol.cst]; ext <;> simp <;> ring
    rw [e]
    refine nsq_add (by positivity) (by positivity) ?_ ?_
    · rw [nsq_mul, mul_pow, norm_real, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by positivity)]
      exact mul_le_mul (pow_le_pow_left₀ (by positivity) (by linarith) 2) hz (nsq_nonneg _) (by positivity)
    · rw [nsq_mul, norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have t : nsq (2 * z.1 * z.2, z.1 ^ 2 + -z.2 ^ 2) ≤ 2 * (R ^ 2) ^ 2 := by
        refine (nsq_pair (p := 2 * ‖z.1‖ * ‖z.2‖) (q := ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) (le_of_eq (by simp)) ((norm_add_le _ _).trans_eq (by rw [norm_neg]; simp))).trans ?_
        have q := pow_le_pow_left₀ (by positivity) h 2
        nlinarith [sq_nonneg (‖z.1‖ ^ 2 - ‖z.2‖ ^ 2)]
      have p : 0 ≤ (R ^ 2) ^ 2 := by positivity
      calc _ ≤ 2.5761 ^ 2 * (2 * (R ^ 2) ^ 2) := mul_le_mul (pow_le_pow_left₀ (by positivity) (by linarith) 2) t (nsq_nonneg _) (by positivity)
        _ = 2.5761 ^ 2 * 2 * (R ^ 2) ^ 2 := by ring
        _ ≤ 3.6434 ^ 2 * (R ^ 2) ^ 2 := mul_le_mul_of_nonneg_right (by norm_num) p
        _ = _ := by ring
end

theorem l9 {R : ℝ} (hR : 0 ≤ R) {a g : Fin 3 → ℝ} (h0 : R + R ^ 2 / 2 + 27 / 32 * R ^ 4 ≤ a 0 ∧ 1 + (R + 3.4 * R ^ 3) ≤ g 0) (h1 : 3 / 4 * R + 3 / 4 * R ^ 2 + 2 * R ^ 3 ≤ a 1 ∧ 3 / 4 + (3 / 2 * R + 6 * R ^ 2) ≤ g 1)
    (h2 : (1.4418 + (1.9289 * R ^ 2 + 1.2145 * R ^ 3)) * (5 / 16 * (1 + R + 2 * R ^ 2 + 2 * R ^ 3)) ≤ a 2 ∧
      (1.4418 + (1.9289 * R ^ 2 + 1.2145 * R ^ 3)) * (5 / 16 + (5 / 4 * R + 15 / 8 * R ^ 2)) + 5 / 16 * (1 + R + 2 * R ^ 2 + 2 * R ^ 3) * (3.8578 * R + 3.6434 * R ^ 2) ≤ g 2) (k i : Fin 3) : (p9 k i).Le R (a k) (g k) := by
  fin_cases k
  · exact ((lP hR).rt (ca_sa i)).mono h0.1 h0.2
  · exact ((lQ hR).rt (ca_sa i)).mono h1.1 h1.2
  · exact ((lS hR).mul ((lT hR).rt (ca_sa i))).mono h2.1 h2.2

end Bolza.PaperSkeleton.IntegratedChart.TrialSlices.PolynomialBounds
