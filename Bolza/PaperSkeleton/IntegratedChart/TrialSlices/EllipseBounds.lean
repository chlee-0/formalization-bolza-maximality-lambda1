/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.IntegratedChart.TrialSlices.Extension
import Bolza.PaperSkeleton.IntegratedChart.TrialSlices.PolynomialBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-! Ellipse bounds on the reference jets for the two trapezoid
slices and the triangle. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.IntegratedChart.TrialSlices.EllipseBounds

open LengthMap Set Complex ThinPartVertexJoukowski ThinPartEllipseDomain
open Reference Extension TrialPolynomials PolynomialBounds

theorem cosh_38 : Real.cosh (Real.pi * (3 / 8)) ≤ 2.15 := by
  refine (Real.cosh_le_exp_half_sq _).trans ?_
  have p := Real.pi_lt_d4; have p0 := Real.pi_pos
  have a : (Real.pi * (3 / 8)) ^ 2 / 2 ≤ 0.6944 := by nlinarith
  refine (Real.exp_le_exp.2 a).trans ?_
  have u := Real.add_one_le_exp (-0.1736 : ℝ)
  have e : Real.exp 0.6944 = (1 / Real.exp (-0.1736)) ^ 4 := by rw [one_div, ← Real.exp_neg, ← Real.exp_nat_mul]; norm_num
  rw [e]
  have v : 1 / Real.exp (-0.1736) ≤ 1 / 0.8264 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  exact (pow_le_pow_left₀ (by positivity) v 4).trans (by norm_num)
theorem trig_le {r : ℂ} (hr : |r.im| ≤ 3 / 8) : ‖cos (Real.pi * r)‖ ≤ 2.15 ∧ ‖sin (Real.pi * r)‖ ≤ 2.15 := by
  have p0 := Real.pi_pos
  have im : ((Real.pi : ℂ) * r).im = Real.pi * r.im := by simp
  have c : Real.cosh (Real.pi * r.im) ≤ 2.15 := by
    refine le_trans ?_ cosh_38
    rw [Real.cosh_le_cosh, abs_mul, abs_of_pos p0, abs_of_pos (show 0 < Real.pi * (3 / 8) by positivity)]; exact mul_le_mul_of_nonneg_left hr p0.le
  have n1 : ‖exp ((Real.pi : ℂ) * r * I)‖ = Real.exp (-(Real.pi * r.im)) := by rw [norm_exp]; congr 1; simp
  have n2 : ‖exp (-((Real.pi : ℂ) * r) * I)‖ = Real.exp (Real.pi * r.im) := by rw [norm_exp]; congr 1; simp
  have t : (Real.exp (-(Real.pi * r.im)) + Real.exp (Real.pi * r.im)) / 2 = Real.cosh (Real.pi * r.im) := by rw [Real.cosh_eq]; ring
  constructor
  · rw [Complex.cos, norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num]
    refine le_trans ?_ (t.trans_le c)
    exact div_le_div_of_nonneg_right ((norm_add_le _ _).trans_eq (by rw [n1, n2])) two_pos.le
  · rw [Complex.sin, norm_div, norm_mul, norm_I, mul_one, show ‖(2 : ℂ)‖ = 2 by norm_num]
    refine le_trans ?_ (t.trans_le c)
    exact div_le_div_of_nonneg_right ((norm_sub_le _ _).trans_eq (by rw [n1, n2]; ring)) two_pos.le
theorem tr_le {r : ℂ} (hr : |r.im| ≤ 3 / 8) (k i j : Fin 3) : ‖cu i j (tr k r)‖ ≤ 2.15 ∧ ‖cu i j (ts k r)‖ ≤ 6.76 := by
  obtain ⟨c, s⟩ := trig_le hr
  have p := Real.pi_lt_d4; have p0 := Real.pi_pos
  have q {z : ℂ} (hz : ‖z‖ ≤ 2.15) : ‖(Real.pi : ℂ) * z‖ ≤ 6.76 := by
    rw [norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos p0]; exact (mul_le_mul p.le hz (norm_nonneg _) (by norm_num)).trans (by norm_num)
  unfold cu; split_ifs
  · fin_cases k
    · constructor <;> simp [tr, ts] <;> norm_num
    · exact ⟨c, by change ‖-(Real.pi : ℂ) * _‖ ≤ _; rw [neg_mul, norm_neg]; exact q s⟩
    · exact ⟨s, q c⟩
  · constructor <;> simp <;> norm_num

theorem ex_le {K L τ σ : ℂ} {a e : CJ} {κ l φ ξ η φ' ξ' η' t s : ℝ} (hK : ‖K‖ ≤ κ) (hL : ‖L‖ ≤ l) (hτ : ‖τ‖ ≤ t) (hσ : ‖σ‖ ≤ s) (h : a.Le φ ξ η) (h' : e.Le φ' ξ' η') :
    (ex K L τ σ a e).Le (φ + κ * (t + φ')) (ξ + κ * (s + ξ')) (η + l * (t + φ')) := by
  have m {A B : ℂ} {p q : ℝ} (hA : ‖A‖ ≤ p) (hB : ‖B‖ ≤ q) : ‖A * B‖ ≤ p * q := by rw [norm_mul]; exact mul_le_mul hA hB (norm_nonneg _) ((norm_nonneg _).trans hA)
  have d1 := (norm_sub_le τ e.f).trans (add_le_add hτ h'.f); have d2 := (norm_sub_le σ e.x).trans (add_le_add hσ h'.x)
  exact ⟨(norm_add_le _ _).trans (add_le_add h.f (m hK d1)), (norm_add_le _ _).trans (add_le_add h.x (m hK d2)), (norm_sub_le _ _).trans (add_le_add h.y (m hL d1))⟩

/-! ## Bounds on the ellipse -/

theorem real_ellipse {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) : (r : ℂ) ∈ ellipse 0 1 2 := by
  refine ⟨8 / 5 * (r - 1 / 2), 0, ?_, ?_, ?_⟩
  · nlinarith [hr.1, hr.2]
  · rw [ofReal_re, major]; norm_num; ring
  · simp

theorem unit_r {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) : ‖(1 - (v : ℂ)) ^ 3‖ ≤ 1 ∧ ‖3 * (1 - (v : ℂ)) ^ 2‖ ≤ 3 := by
  have n1 : ‖1 - (v : ℂ)‖ ≤ 1 := by rw [← ofReal_one, ← ofReal_sub, norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hv.2)]; linarith [hv.1]
  have n0 := norm_nonneg (1 - (v : ℂ))
  refine ⟨by rw [norm_pow]; exact pow_le_one₀ n0 n1, ?_⟩
  rw [norm_mul, norm_pow, show ‖(3 : ℂ)‖ = 3 by norm_num]; nlinarith [pow_le_one₀ n0 n1 (n := 2)]
theorem unit_v {v : ℂ} (hv : v ∈ ellipse 0 1 2) : ‖(1 - v) ^ 3‖ ≤ 1.4239 ∧ ‖3 * (1 - v) ^ 2‖ ≤ 3.7969 := by
  obtain ⟨a, _, l, u, _⟩ := ellipse_two hv
  have n0 := norm_nonneg (1 - v)
  have n1 : ‖1 - v‖ ≤ 9 / 8 := by
    have : 1 / 8 ≤ ‖v‖ ∨ ‖v‖ < 1 / 8 := le_or_gt _ _
    rcases this with h | h
    · linarith
    · have := norm_sub_le (1 : ℂ) v; rw [norm_one] at this; linarith
  refine ⟨by rw [norm_pow]; exact (pow_le_pow_left₀ n0 n1 3).trans (by norm_num), ?_⟩
  rw [norm_mul, norm_pow, show ‖(3 : ℂ)‖ = 3 by norm_num]; nlinarith [pow_le_pow_left₀ n0 n1 2]

/-- bounds of the nine functions: `(φ, ξ, η)` for complex `r`, complex `v` on a trapezoid, and the triangle -/
def br : Fin 3 → ℝ × ℝ × ℝ := ![(6.85, 37.4, 28.8), (9.2, 53.5, 40.4), (19.4, 175.8, 117)]
def bv : Fin 3 → ℝ × ℝ × ℝ := ![(10.6, 56.7, 42.3), (14.1, 76.9, 55.5), (35.3, 309.3, 220.3)]
def bt : Fin 3 → ℝ × ℝ × ℝ := ![(5.9, 32.2, 32.2), (8.4, 39.7, 39.7), (33.7, 266.5, 266.5)]

theorem q_one (k i : Fin 3) : (q9 k i).Le 1 (![2.35, 3.5, 8.61] k) (![5.4, 8.25, 29.86] k) :=
  (l9 zero_le_one (a := ![2.35, 3.5, 8.61]) (g := ![5.4, 8.25, 29.86]) (by constructor <;> simp <;> norm_num) (by constructor <;> simp <;> norm_num) (by constructor <;> simp <;> norm_num) k i).rt fr_sq
theorem q_five (k i : Fin 3) : (q9 k i).Le (5 / 4) (![4.1, 6.02, 19.83] k) (![8.9, 12, 63.36] k) :=
  (l9 (by norm_num) (a := ![4.1, 6.02, 19.83]) (g := ![8.9, 12, 63.36]) (by constructor <;> simp <;> norm_num) (by constructor <;> simp <;> norm_num) (by constructor <;> simp <;> norm_num) k i).rt fr_sq
theorem q_tri (k i : Fin 3) : (q9 k i).Le 1.4143 (![5.9, 8.4, 33.7] k) (![12.17, 15, 100.7] k) :=
  (l9 (by norm_num) (a := ![5.9, 8.4, 33.7]) (g := ![12.17, 15, 100.7]) (by constructor <;> simp <;> norm_num) (by constructor <;> simp <;> norm_num) (by constructor <;> simp <;> norm_num) k i).rt fr_sq

theorem E_r (k i j : Fin 3) {r : ℂ} (hr : r ∈ ellipse 0 1 2) {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) : LeT (br k) (E k i (some j) r v) := by
  obtain ⟨_, _, _, _, _, _, im⟩ := th_ellipse (bolza.pos j) (bolza.le j) hr
  obtain ⟨n1, n2⟩ := unit_r hv; obtain ⟨t1, t2⟩ := tr_le im k i j
  have B (v : ℝ) (hv : v ∈ Icc (0 : ℝ) 1) := (HalfLengths.bolza_long.sizes j).bounds_r (e := 0) HalfLengths.bolza_long hr hv (by simpa using (lt_of_lt_of_le (by norm_num) (HalfLengths.bolza_long.low_r j hr hv).2).le)
  have J (v : ℝ) (hv : v ∈ Icc (0 : ℝ) 1) := jet_le (δ := 2.8285) (q_one k i) (by norm_num) ((B v hv).z.trans (by norm_num)) ((B v hv).u.trans (by norm_num)) ((B v hv).v.trans (by norm_num))
  have j0 := J 0 ⟨le_rfl, zero_le_one⟩; rw [ofReal_zero] at j0
  have := ex_le n1 n2 t1 t2 (J v hv) j0
  refine this.mono ?_ ?_ ?_ <;> fin_cases k <;> simp [br] <;> norm_num
theorem E_v (k i j : Fin 3) {v : ℂ} (hv : v ∈ ellipse 0 1 2) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) : LeT (bv k) (E k i (some j) r v) := by
  obtain ⟨n1, n2⟩ := unit_v hv; obtain ⟨t1, t2⟩ := tr_le (r := r) (by simp; norm_num) k i j
  have B := (HalfLengths.bolza_long.sizes j).bounds_v (e := 0) HalfLengths.bolza_long hv hr (by simpa using (lt_of_lt_of_le (by norm_num) (HalfLengths.bolza_long.low_v j hv hr).2).le)
  have J := jet_le (δ := 2.8285) (q_five k i) (by norm_num) (B.z.trans (by norm_num)) (B.u.trans (by norm_num)) (B.v.trans (by norm_num))
  have hr' : (r : ℂ) ∈ ellipse 0 1 2 := real_ellipse hr
  have B0 := (HalfLengths.bolza_long.sizes j).bounds_r (e := 0) HalfLengths.bolza_long hr' (v := 0) ⟨le_rfl, zero_le_one⟩ (by simpa using (lt_of_lt_of_le (by norm_num) (HalfLengths.bolza_long.low_r j hr' (v := 0) ⟨le_rfl, zero_le_one⟩).2).le)
  have j0 := jet_le (δ := 2.8285) (q_one k i) (by norm_num) (B0.z.trans (by norm_num)) (B0.u.trans (by norm_num)) (B0.v.trans (by norm_num)); rw [ofReal_zero] at j0
  have := ex_le n1 n2 t1 t2 J j0
  refine this.mono ?_ ?_ ?_ <;> fin_cases k <;> simp [bv] <;> norm_num
theorem E_t (k i : Fin 3) {r v : ℂ} (h : HalfLengths.Good r v) : LeT (bt k) (E k i none r v) := by
  have B := (h.both bolza).2
  refine (jet_le (δ := 2.6458) (q_tri k i) (by norm_num) (B.z.trans (by norm_num)) (B.u.trans (by norm_num)) (B.v.trans (by norm_num))).mono ?_ ?_ ?_ <;> fin_cases k <;> simp [bt] <;> norm_num

end Bolza.PaperSkeleton.IntegratedChart.TrialSlices.EllipseBounds
