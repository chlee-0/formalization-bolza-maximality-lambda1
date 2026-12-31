/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.IntegratedChart.LengthTanh

/-! Analytic slices of the length energy on the trapezoids, first part: the columns of a trapezoid for complex parameters in the frame of its cuff, with
`1 - Z·Z` and the determinant, and the sizes of the frame for half-lengths `a i ≥ 1.365`. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.IntegratedChart.LengthMap
open Set Complex KYBall.KYNativeZQuadrature ThinPartVertexJoukowski ThinPartEllipseDomain SurfaceTheta.DoubleTrial.KleinDensity

namespace HalfLengths
variable (H : HalfLengths)

/-! ## The frame of one cuff -/

/-- The combination of `n i` and `n (i + 1)` with sum `s` and difference `d` of the coefficients. -/
def pr (i : Fin 3) (s d : ℂ) : ℂ × ℂ :=
  ((s + d) / 2 * (H.n i).1 + (s - d) / 2 * (H.n (i + 1)).1, (s + d) / 2 * (H.n i).2 + (s - d) / 2 * (H.n (i + 1)).2)

theorem dots (i) : (H.n i).1 * (H.n i).1 + (H.n i).2 * (H.n i).2 = H.T ∧ (H.n (i + 1)).1 * (H.n (i + 1)).1 + (H.n (i + 1)).2 * (H.n (i + 1)).2 = H.T ∧
    (H.n i).1 * (H.n (i + 1)).1 + (H.n i).2 * (H.n (i + 1)).2 = H.T - H.x i / 2 := ⟨H.dot_self i, H.dot_self (i + 1), H.dot_next i⟩

theorem pr_dot (i) (s d : ℂ) : dotC (H.pr i s d) (H.pr i s d) = s ^ 2 * (H.T - H.x i / 4 : ℝ) + d ^ 2 * (H.x i / 4 : ℝ) := by
  obtain ⟨a, b, c⟩ := H.dots i
  have a := congrArg (ofReal : ℝ → ℂ) a; have b := congrArg (ofReal : ℝ → ℂ) b; have c := congrArg (ofReal : ℝ → ℂ) c
  push_cast at a b c ⊢; simp only [dotC, pr]
  linear_combination (s + d) ^ 2 / 4 * a + (s - d) ^ 2 / 4 * b + (s + d) * (s - d) / 2 * c

theorem pr_nsq (i) (s d : ℂ) : nsq (H.pr i s d) = ‖s‖ ^ 2 * (H.T - H.x i / 4) + ‖d‖ ^ 2 * (H.x i / 4) := by
  obtain ⟨a, b, c⟩ := H.dots i
  have e (s d : ℂ) (p q : ℝ) : ‖(s + d) / 2 * p + (s - d) / 2 * q‖ ^ 2 = ((s.re + d.re) / 2 * p + (s.re - d.re) / 2 * q) ^ 2 + ((s.im + d.im) / 2 * p + (s.im - d.im) / 2 * q) ^ 2 := by
    have : (s + d) / 2 * p + (s - d) / 2 * q = ⟨(s.re + d.re) / 2 * p + (s.re - d.re) / 2 * q, (s.im + d.im) / 2 * p + (s.im - d.im) / 2 * q⟩ := by
      apply Complex.ext <;> simp
    rw [this, ← normSq_eq_norm_sq, normSq_mk]; ring
  simp only [nsq, pr]
  rw [e, e, ← normSq_eq_norm_sq, ← normSq_eq_norm_sq, normSq_apply, normSq_apply]
  linear_combination ((s.re + d.re) ^ 2 + (s.im + d.im) ^ 2) / 4 * a + ((s.re - d.re) ^ 2 + (s.im - d.im) ^ 2) / 4 * b +
    ((s.re + d.re) * (s.re - d.re) + (s.im + d.im) * (s.im - d.im)) / 2 * c

theorem pr_cross (i) (s d s' d' : ℂ) : crossC (H.pr i s d) (H.pr i s' d') = (d * s' - s * d') / 2 * H.g i := by
  have c : (H.n i).1 * (H.n (i + 1)).2 - (H.n i).2 * (H.n (i + 1)).1 = H.g i := H.cross_next i
  have c := congrArg (ofReal : ℝ → ℂ) c
  push_cast at c; simp only [crossC, pr]; linear_combination (d * s' - s * d') / 2 * c

theorem pr_analytic (i) {s d : ℂ → ℂ} {w : ℂ} (hs : AnalyticAt ℂ s w) (hd : AnalyticAt ℂ d w) : AnalyticAt ℂ (fun t => H.pr i (s t) (d t)) w := by
  have two : AnalyticAt ℂ (fun _ : ℂ => (2 : ℂ)) w := analyticAt_const
  have a := (hs.add hd).div two two_ne_zero; have b := (hs.sub hd).div two two_ne_zero
  exact ((a.mul analyticAt_const).add (b.mul analyticAt_const)).prod ((a.mul analyticAt_const).add (b.mul analyticAt_const))

/-! ## The columns of a trapezoid for complex parameters -/

def t0 (i : Fin 3) : ℝ := Real.tanh (H.a i / 2)
/-- The factor of the first column. -/
def cc (i : Fin 3) (r v : ℂ) : ℂ := (1 - v) * (H.frame.h * H.t0 i * H.a i / 2 : ℝ) * (1 - th (H.a i) r ^ 2) + v * H.frame.k
def ee (i : Fin 3) (r : ℂ) : ℂ := (H.frame.h * H.t0 i : ℝ) * th (H.a i) r - H.frame.k * (2 * r - 1)

def trp (i : Fin 3) (r v : ℂ) : Cols where
  z := H.pr i ((1 - v) * H.frame.h + v * H.frame.k) (-((1 - v) * ((H.frame.h * H.t0 i : ℝ) * th (H.a i) r) + v * (H.frame.k * (2 * r - 1))))
  u := H.pr i 0 (-2 * H.cc i r v)
  v := H.pr i (H.frame.k - H.frame.h) (H.ee i r)

theorem th_real (a r : ℝ) : th a r = (Real.tanh (a * (r - 1 / 2)) : ℂ) := by rw [th, ofReal_tanh]; push_cast; rfl

theorem trp_real (i) (r v : ℝ) : H.trp i r v = H.cols (some i) (r, v) := by
  have hp := H.p_eq i r; have hd := H.dp_eq i r
  simp only [trp, cols, cc, ee, th_real, pr, up, Z, X, Y, c, Frame.trap, Frame.α, Frame.β, show H.frame.n = H.n from rfl, show H.frame.p = H.p from rfl, hp, hd, t0]
  congr 1 <;> ext <;> simp <;> ring

theorem hT : H.frame.h ^ 2 * (H.T - 1) = 1 := by
  change (1 / H.τ) ^ 2 * _ = 1
  rw [← H.τ_sq]; have := H.τ_pos.ne'; field_simp

theorem k_h : H.frame.k * H.T = H.frame.h * (H.T - 1) := by
  rw [H.kT, ← H.τ_sq]; change _ = 1 / H.τ * _; have := H.τ_pos.ne'; field_simp

theorem t0_sq (i) : H.t0 i ^ 2 * (H.x i / 4) = H.x i / 4 - 1 := by
  have e : H.x i / 4 = Real.cosh (H.a i / 2) ^ 2 := by
    have := Real.cosh_two_mul (H.a i / 2); rw [show 2 * (H.a i / 2) = H.a i by ring, Real.sinh_sq] at this; unfold x; linarith
  rw [e, t0, Real.tanh_eq_sinh_div_cosh, div_pow, div_mul_cancel₀ _ (pow_pos (Real.cosh_pos _) 2).ne', Real.sinh_sq]

theorem kk : H.frame.k ^ 2 * H.T = 1 - 1 / H.T := by have := H.T_pos.ne'; field_simp; linear_combination H.k_sq

theorem trp_W (i) (r v : ℂ) : (H.trp i r v).W = (1 - v) * ((H.frame.h ^ 2 * (H.x i / 4 - 1) : ℝ) * (1 - th (H.a i) r ^ 2)) +
    v * ((1 / H.T : ℝ) + (H.frame.k ^ 2 * H.x i : ℝ) * (r * (1 - r))) +
    v * (1 - v) * (((H.frame.h - H.frame.k) ^ 2 * (H.T - H.x i / 4) : ℝ) + (H.x i / 4 : ℝ) * H.ee i r ^ 2) := by
  have a := congrArg (ofReal : ℝ → ℂ) H.hT; have b := congrArg (ofReal : ℝ → ℂ) H.kk; have c := congrArg (ofReal : ℝ → ℂ) (H.t0_sq i)
  push_cast at a b c
  rw [Cols.W, trp, pr_dot, ee]; push_cast
  linear_combination -(1 - v) * a - v * b - (1 - v) * H.frame.h ^ 2 * th (H.a i) r ^ 2 * c

theorem trp_D (i) (r v : ℂ) : (H.trp i r v).D = H.cc i r v * ((H.frame.h - H.frame.k) * H.g i : ℝ) := by
  rw [Cols.D, trp, pr_cross]; push_cast; ring

theorem trp_analytic (i) {r v : ℂ → ℂ} {w : ℂ} (hr : AnalyticAt ℂ r w) (hv : AnalyticAt ℂ v w) (h0 : cosh (H.a i * (r w - 1 / 2)) ≠ 0) :
    Cols.Analytic (fun t => H.trp i (r t) (v t)) w := by
  have one : AnalyticAt ℂ (fun _ : ℂ => (1 : ℂ)) w := analyticAt_const
  have two : AnalyticAt ℂ (fun _ : ℂ => (2 : ℂ)) w := analyticAt_const
  have a : AnalyticAt ℂ (fun t => (H.a i : ℂ) * (r t - 1 / 2)) w := analyticAt_const.mul (hr.sub analyticAt_const)
  have T : AnalyticAt ℂ (fun t => th (H.a i) (r t)) w := by
    have := (analyticAt_sinh.comp a).div (analyticAt_cosh.comp a) h0
    refine this.congr (Filter.Eventually.of_forall fun t => ?_)
    simp only [th, tanh_eq_sinh_div_cosh]; rfl
  have E : AnalyticAt ℂ (fun t => H.ee i (r t)) w := (analyticAt_const.mul T).sub (analyticAt_const.mul ((two.mul hr).sub one))
  have C : AnalyticAt ℂ (fun t => H.cc i (r t) (v t)) w := (((one.sub hv).mul analyticAt_const).mul (one.sub (T.pow 2))).add (hv.mul analyticAt_const)
  exact ⟨H.pr_analytic i (((one.sub hv).mul analyticAt_const).add (hv.mul analyticAt_const))
      (((one.sub hv).mul (analyticAt_const.mul T)).add (hv.mul (analyticAt_const.mul ((two.mul hr).sub one)))).neg,
    H.pr_analytic i analyticAt_const (analyticAt_const.mul C), H.pr_analytic i analyticAt_const E⟩

/-! ## The sizes -/

theorem Δ_min {x y z m : ℝ} (hm : 0 < m) (hx : m ≤ x) (hy : m ≤ y) (hz : m ≤ z) :
    m * (2 * x * y + 2 * y * z + 2 * z * x - x ^ 2 - y ^ 2 - z ^ 2) ≤ 3 * (x * y * z) := by
  obtain ⟨a, rfl⟩ := exists_add_of_le hx; obtain ⟨b, rfl⟩ := exists_add_of_le hy; obtain ⟨c, rfl⟩ := exists_add_of_le hz
  have a0 : 0 ≤ a := by linarith
  have b0 : 0 ≤ b := by linarith
  have c0 : 0 ≤ c := by linarith
  have : 0 ≤ m ^ 2 * (a + b + c) + m * (a * b + b * c + c * a + a ^ 2 + b ^ 2 + c ^ 2) + 3 * (a * b * c) := by positivity
  linarith

/-- The hypothesis of the trapezoids: no cuff is short. -/
def Long : Prop := ∀ i, 1.365 ≤ H.a i

theorem exp_low : 3.9135 ≤ Real.exp 1.365 ∧ Real.exp 1.365 ≤ 4.2808 := by
  have u : Real.exp 1.365 = Real.exp 1 * Real.exp 0.365 := by rw [← Real.exp_add]; norm_num
  have a : 1.4397 ≤ Real.exp 0.365 := by
    have := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 0.365 by norm_num) 4
    refine le_trans ?_ this
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have b : Real.exp 0.365 ≤ 1 / 0.635 := by
    have := Real.add_one_le_exp (-0.365 : ℝ)
    rw [Real.exp_neg] at this
    rw [le_div_iff₀ (by norm_num)]
    have := mul_le_mul_of_nonneg_left this (Real.exp_pos 0.365).le
    rw [mul_inv_cancel₀ (Real.exp_pos _).ne'] at this
    linarith
  rw [u]
  constructor
  · refine le_trans ?_ (mul_le_mul Real.exp_one_gt_d9.le a (by norm_num) (Real.exp_pos _).le); norm_num
  · refine (mul_le_mul Real.exp_one_lt_d9.le b (Real.exp_pos _).le (by norm_num)).trans ?_; norm_num

theorem cosh_low : 2.08 ≤ Real.cosh 1.365 ∧ Real.cosh 1.365 ≤ 2.4 := by
  obtain ⟨a, b⟩ := exp_low
  have p := Real.exp_pos 1.365; have e := mul_inv_cancel₀ p.ne'
  have i0 : 0 < (Real.exp 1.365)⁻¹ := inv_pos.mpr p
  rw [Real.cosh_eq, Real.exp_neg]
  constructor <;> nlinarith

variable {H}

theorem Long.x_ge (hH : H.Long) (i) : 6.16 ≤ H.x i := by
  have : Real.cosh 1.365 ≤ Real.cosh (H.a i) := Real.cosh_le_cosh.mpr (by rw [abs_of_pos (by norm_num), abs_of_pos (H.pos i)]; exact hH i)
  unfold x; linarith [cosh_low.1]

theorem Long.T_ge (hH : H.Long) : 2.05 ≤ H.T := by
  have := Δ_min (by norm_num : (0 : ℝ) < 6.16) (hH.x_ge 0) (hH.x_ge 1) (hH.x_ge 2)
  have e : H.Δ = 2 * H.x 0 * H.x 1 + 2 * H.x 1 * H.x 2 + 2 * H.x 2 * H.x 0 - H.x 0 ^ 2 - H.x 1 ^ 2 - H.x 2 ^ 2 := rfl
  rw [T, le_div_iff₀ H.Δ_pos]; rw [← e] at this; linarith [H.Δ_pos]

/-- The sizes of the frame of one cuff. -/
structure Sizes (H : HalfLengths) (i : Fin 3) : Prop where
  T0 : 2.05 ≤ H.T
  y0 : 1.54 ≤ H.x i / 4
  y1 : H.x i / 4 ≤ 2
  yT : H.x i / 4 ≤ H.T
  h0 : 3 / 5 ≤ H.frame.h ^ 2
  h1 : H.frame.h ^ 2 ≤ 20 / 21
  k0 : 121 / 250 ≤ H.frame.k
  k1 : H.frame.k ≤ 1 / 2
  t : 0 ≤ H.t0 i
  g : 9 / 25 ≤ (H.frame.h - H.frame.k) * H.g i

theorem h_pos (H : HalfLengths) : 0 < H.frame.h := H.frame.k_pos.trans H.frame.k_lt

theorem Long.sizes (hH : H.Long) (i) : H.Sizes i := by
  have T0 := hH.T_ge; have T1 := H.T_le; have hp := H.h_pos; have kp := H.frame.k_pos; have e := H.hT; have k2 := H.k_sq; have kh := H.k_h
  have Tp := H.T_pos
  have k3 : H.frame.k ^ 2 ≤ (1 / 2) ^ 2 := by
    refine le_of_mul_le_mul_right ?_ (pow_pos Tp 2); rw [k2]; nlinarith [sq_nonneg (H.T - 2)]
  have k4 : (121 / 250) ^ 2 ≤ H.frame.k ^ 2 := by
    refine le_of_mul_le_mul_right ?_ (pow_pos Tp 2); rw [k2]; nlinarith
  have x6 := hH.x_ge i; have x7 := hH.x_ge (i + 1); have x8 := hH.x_ge (i + 2)
  have u6 := H.x_lt i; have u7 := H.x_lt (i + 1); have u8 := H.x_lt (i + 2)
  have gp := H.g_pos i
  have G2 : 4 * H.Δ * H.g i ^ 2 = (H.x i * (H.x (i + 1) + H.x (i + 2) - H.x i)) ^ 2 := by
    rw [← H.g_mul i, mul_pow, mul_pow, Real.sq_sqrt H.Δ_pos.le]; ring
  have TD : H.T * H.Δ = H.x i * (H.x (i + 1) * H.x (i + 2)) := by rw [H.T_mul]; fin_cases i <;> simp <;> ring
  refine ⟨T0, by linarith, by linarith, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- the distance of the centre from the side
    obtain ⟨a, b, c⟩ := H.dots i
    nlinarith [sq_nonneg ((H.n i).1 + (H.n (i + 1)).1), sq_nonneg ((H.n i).2 + (H.n (i + 1)).2)]
  · nlinarith [sq_nonneg H.frame.h]
  · nlinarith [sq_nonneg H.frame.h]
  · exact (abs_le_of_sq_le_sq' k4 kp.le).2
  · exact (abs_le_of_sq_le_sq' k3 (by norm_num)).2
  · rw [t0, Real.tanh_eq_sinh_div_cosh]; exact div_nonneg (Real.sinh_nonneg_iff.mpr (by linarith [H.pos i])) (Real.cosh_pos _).le
  · have hk : (H.frame.h - H.frame.k) * H.T = H.frame.h := by linear_combination -kh
    have q : 0 ≤ (H.frame.h - H.frame.k) * H.g i := (mul_pos (sub_pos.mpr H.frame.k_lt) gp).le
    refine (abs_le_of_sq_le_sq' ?_ q).2
    have s1 : 12.32 - H.x i ≤ H.x (i + 1) + H.x (i + 2) - H.x i := by linarith
    have s2 : (12.32 - H.x i) ^ 2 ≤ (H.x (i + 1) + H.x (i + 2) - H.x i) ^ 2 := pow_le_pow_left₀ (by linarith) s1 2
    have s3 : 147.5 ≤ H.x i * (12.32 - H.x i) ^ 2 := by nlinarith [mul_nonneg (sub_nonneg.mpr u6.le) (sub_nonneg.mpr x6), mul_nonneg (mul_nonneg (sub_nonneg.mpr u6.le) (sub_nonneg.mpr x6)) (sub_nonneg.mpr u6.le)]
    have s4 : 147.5 ≤ H.x i * (H.x (i + 1) + H.x (i + 2) - H.x i) ^ 2 := s3.trans (mul_le_mul_of_nonneg_left s2 (by linarith))
    have s5 : H.x (i + 1) * H.x (i + 2) ≤ 64 := by nlinarith
    have s6 : (H.T - 1) * H.T ≤ 40 / 9 := by nlinarith
    have s7 : (H.T - 1) * H.T * (H.x (i + 1) * H.x (i + 2)) ≤ 40 / 9 * 64 := mul_le_mul s6 s5 (mul_nonneg (by linarith) (by linarith)) (by norm_num)
    -- multiply by `4 Δ (T - 1) T²`
    have p : 0 < 4 * H.Δ * ((H.T - 1) * H.T ^ 2) := mul_pos (mul_pos four_pos H.Δ_pos) (mul_pos (by linarith) (pow_pos Tp 2))
    refine le_of_mul_le_mul_right ?_ p
    have l : ((H.frame.h - H.frame.k) * H.g i) ^ 2 * (4 * H.Δ * ((H.T - 1) * H.T ^ 2)) = H.x i * (H.x i * (H.x (i + 1) + H.x (i + 2) - H.x i) ^ 2) := by
      calc _ = ((H.frame.h - H.frame.k) * H.T) ^ 2 * (H.T - 1) * (4 * H.Δ * H.g i ^ 2) := by ring
        _ = _ := by rw [hk, e, G2]; ring
    have r : (9 / 25 : ℝ) ^ 2 * (4 * H.Δ * ((H.T - 1) * H.T ^ 2)) = H.x i * ((9 / 25) ^ 2 * 4 * ((H.T - 1) * H.T * (H.x (i + 1) * H.x (i + 2)))) := by
      linear_combination (9 / 25) ^ 2 * 4 * (H.T - 1) * H.T * TD
    rw [l, r]
    exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)

end HalfLengths
end Bolza.PaperSkeleton.IntegratedChart.LengthMap

#print axioms Bolza.PaperSkeleton.IntegratedChart.LengthMap.HalfLengths.trp_real
#print axioms Bolza.PaperSkeleton.IntegratedChart.LengthMap.HalfLengths.trp_W
#print axioms Bolza.PaperSkeleton.IntegratedChart.LengthMap.HalfLengths.trp_D
#print axioms Bolza.PaperSkeleton.IntegratedChart.LengthMap.HalfLengths.Long.sizes
