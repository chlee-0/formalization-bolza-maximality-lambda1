/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.IntegratedChart.LengthTrapezoid
import Bolza.PaperSkeleton.IntegratedChart.LengthGaussRule

/-! Analytic slices of the length energy on the trapezoids, second part: the bounds on the ellipse of `ρ = 2` for half-lengths `a i ≥ 1.365`; then the
length energy from the rule of order 23 in both variables without a slice premise. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.IntegratedChart.LengthMap
open Set Complex KYBall.KYNativeZQuadrature ThinPartVertexJoukowski ThinPartEllipseDomain SurfaceTheta.DoubleTrial.KleinDensity

namespace HalfLengths
variable {H : HalfLengths} {i : Fin 3}

theorem convex_sq {p q A B : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) : (p * A + q * B) ^ 2 ≤ (p + q) * (p * A ^ 2 + q * B ^ 2) := by
  nlinarith [mul_nonneg (mul_nonneg hp hq) (sq_nonneg (A - B))]

/-- `(h t₀)²` times `x / 4` -/
theorem ht_sq (H : HalfLengths) (i) : (H.frame.h * H.t0 i) ^ 2 * (H.x i / 4) = H.frame.h ^ 2 * (H.x i / 4 - 1) := by
  linear_combination H.frame.h ^ 2 * H.t0_sq i

/-- The value of the first factor at `v = 0`, `θ = 0`. -/
def c0 (H : HalfLengths) (i : Fin 3) : ℝ := H.frame.h * H.t0 i * H.a i / 2

theorem Sizes.ht (S : H.Sizes i) : 0 ≤ H.frame.h * H.t0 i ∧ H.frame.h * H.t0 i ≤ 7 / 10 ∧ 0.4586 ≤ H.frame.h * H.t0 i := by
  have p := mul_nonneg H.h_pos.le S.t; have e := H.ht_sq i
  have y0 := S.y0; have y1 := S.y1; have h0 := S.h0; have h1 := S.h1
  have yp : 0 < H.x i / 4 := by linarith
  refine ⟨p, (abs_le_of_sq_le_sq' ?_ (by norm_num)).2, (abs_le_of_sq_le_sq' ?_ p).2⟩ <;> refine le_of_mul_le_mul_right ?_ yp <;> rw [e] <;> nlinarith

theorem Sizes.c0_mem (S : H.Sizes i) (hH : H.Long) : 0.312 ≤ H.c0 i ∧ H.c0 i ≤ 0.615 := by
  obtain ⟨p, a, b⟩ := S.ht; have l := hH i; have u := H.le i
  unfold c0; constructor <;> nlinarith

theorem Sizes.hk (S : H.Sizes i) : (H.frame.h - H.frame.k) ^ 2 * (H.T - H.x i / 4) ≤ 1 / H.T ^ 2 ∧ (H.frame.h - H.frame.k) ^ 2 * (H.T - H.x i / 4) ≤ 1 / 4 ∧
    0 ≤ (H.frame.h - H.frame.k) ^ 2 * (H.T - H.x i / 4) := by
  have Tp := H.T_pos; have T0 := S.T0
  have e : (H.frame.h - H.frame.k) ^ 2 * H.T ^ 2 = H.frame.h ^ 2 := by rw [← mul_pow]; congr 1; linear_combination -H.k_h
  have a : (H.frame.h - H.frame.k) ^ 2 * (H.T - H.x i / 4) ≤ 1 / H.T ^ 2 := by
    rw [le_div_iff₀ (pow_pos Tp 2), mul_right_comm, e]
    have := mul_le_mul_of_nonneg_left (show H.T - H.x i / 4 ≤ H.T - 1 by linarith [S.y0]) (sq_nonneg H.frame.h)
    rwa [H.hT] at this
  refine ⟨a, a.trans ?_, mul_nonneg (sq_nonneg _) (sub_nonneg.mpr S.yT)⟩
  rw [div_le_div_iff₀ (pow_pos Tp 2) four_pos]; nlinarith

/-! ## The point and the second column -/

theorem Sizes.z_le (S : H.Sizes i) {r v : ℂ} {p q : ℝ} (hp : ‖1 - v‖ ≤ p) (hq : ‖v‖ ≤ q) (h1 : ‖th (H.a i) r‖ ≤ 1) (h2 : ‖2 * r - 1‖ ≤ 5 / 4) :
    nsq (H.trp i r v).z ≤ (p + q) ^ 2 := by
  have p0 := (norm_nonneg _).trans hp; have q0 := (norm_nonneg _).trans hq; have hh := H.h_pos.le; have kp := H.frame.k_pos.le
  have t := S.ht.1; have Ty := sub_nonneg.mpr S.yT; have y0 : 0 ≤ H.x i / 4 := by linarith [S.y0]
  have n1 : ‖(1 - v) * H.frame.h + v * H.frame.k‖ ≤ p * H.frame.h + q * H.frame.k := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_real, norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hh, abs_of_nonneg kp]
    exact add_le_add (mul_le_mul_of_nonneg_right hp hh) (mul_le_mul_of_nonneg_right hq kp)
  have n2 : ‖-((1 - v) * ((H.frame.h * H.t0 i : ℝ) * th (H.a i) r) + v * (H.frame.k * (2 * r - 1)))‖ ≤ p * (H.frame.h * H.t0 i) + q * (H.frame.k * (5 / 4)) := by
    rw [norm_neg]; refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_real, norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg t, abs_of_nonneg kp]
    exact add_le_add (mul_le_mul hp (mul_le_of_le_one_right t h1) (by positivity) p0) (mul_le_mul hq (mul_le_mul_of_nonneg_left h2 kp) (by positivity) q0)
  rw [trp, pr_nsq]
  have m1 := mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ (norm_nonneg _) n1 2).trans (convex_sq p0 q0)) Ty
  have m2 := mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ (norm_nonneg _) n2 2).trans (convex_sq p0 q0)) y0
  refine (add_le_add m1 m2).trans ?_
  have e1 := H.hT; have e2 := H.ht_sq i; have e3 := H.kk
  have k1 : H.frame.k ^ 2 * (H.T - H.x i / 4) + (H.frame.k * (5 / 4)) ^ 2 * (H.x i / 4) ≤ 1 := by
    have a := S.yT; have b := sq_nonneg H.frame.k
    have c : 1 - 1 / H.T ≤ 5 / 8 := by rw [sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ H.T_pos]; linarith [H.T_le]
    have := mul_le_mul_of_nonneg_left a b
    nlinarith
  have k2 : H.frame.h ^ 2 * (H.T - H.x i / 4) + (H.frame.h * H.t0 i) ^ 2 * (H.x i / 4) = 1 := by rw [e2]; linear_combination e1
  calc _ = (p + q) * (p * (H.frame.h ^ 2 * (H.T - H.x i / 4) + (H.frame.h * H.t0 i) ^ 2 * (H.x i / 4)) +
        q * (H.frame.k ^ 2 * (H.T - H.x i / 4) + (H.frame.k * (5 / 4)) ^ 2 * (H.x i / 4))) := by ring
    _ ≤ (p + q) * (p * 1 + q * 1) := by rw [k2]; exact mul_le_mul_of_nonneg_left (add_le_add_right (mul_le_mul_of_nonneg_left k1 q0) _) (add_nonneg p0 q0)
    _ = _ := by ring

theorem Sizes.v_le (S : H.Sizes i) {r v : ℂ} (h1 : ‖th (H.a i) r‖ ≤ 1) (h2 : ‖2 * r - 1‖ ≤ 5 / 4) : nsq (H.trp i r v).v ≤ 8 := by
  have kp := H.frame.k_pos.le; obtain ⟨t, t1, _⟩ := S.ht
  have n : ‖H.ee i r‖ ≤ 1.325 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_real, norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg t, abs_of_nonneg kp]
    have := mul_le_mul t1 h1 (norm_nonneg _) (by norm_num); have := mul_le_mul S.k1 h2 (norm_nonneg _) (by norm_num); linarith
  rw [trp, pr_nsq, ← ofReal_sub, norm_real, Real.norm_eq_abs, sq_abs]
  have a := S.hk.2.1; have b := mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) n 2) S.y1 (by linarith [S.y0]) (by norm_num)
  nlinarith

theorem Sizes.u_le (S : H.Sizes i) {r v : ℂ} {m : ℝ} (h : ‖H.cc i r v‖ ≤ m) (hm : m ^ 2 * (H.x i / 4) ≤ 2) : nsq (H.trp i r v).u ≤ 8 := by
  have y0 : 0 ≤ H.x i / 4 := by linarith [S.y0]
  have a := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) h 2) y0
  rw [trp, pr_nsq, norm_zero, norm_mul, norm_neg, show ‖(2 : ℂ)‖ = 2 by norm_num]
  linarith

theorem Sizes.D_ge (S : H.Sizes i) {r v : ℂ} {m : ℝ} (h : m ≤ (H.cc i r v).re) : m * (9 / 25) ≤ ‖(H.trp i r v).D‖ := by
  rw [trp_D, norm_mul, norm_real, Real.norm_eq_abs]
  exact mul_le_mul (h.trans (re_le_norm _)) (S.g.trans (le_abs_self _)) (by norm_num) (norm_nonneg _)

theorem Sizes.cc_le (S : H.Sizes i) (hH : H.Long) {r v : ℂ} {p q m : ℝ} (hp : ‖1 - v‖ ≤ p) (hq : ‖v‖ ≤ q) (hm : ‖1 - th (H.a i) r ^ 2‖ ≤ m) :
    ‖H.cc i r v‖ ≤ p * (H.c0 i * m) + q * H.frame.k := by
  have c : 0 ≤ H.c0 i := by linarith [(S.c0_mem hH).1]
  have kp := H.frame.k_pos.le
  have e : H.cc i r v = (1 - v) * ((H.c0 i : ℂ) * (1 - th (H.a i) r ^ 2)) + v * H.frame.k := by rw [cc, c0, mul_assoc]
  rw [e]; refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, norm_mul, norm_real, norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg kp, abs_of_nonneg c]
  exact add_le_add (mul_le_mul hp (mul_le_mul_of_nonneg_left hm c) (by positivity) ((norm_nonneg _).trans hp)) (mul_le_mul_of_nonneg_right hq kp)

theorem two_sub {r : ℂ} (h : ‖r‖ + ‖1 - r‖ ≤ 5 / 4) : ‖2 * r - 1‖ ≤ 5 / 4 := by
  rw [show 2 * r - 1 = r - (1 - r) by ring]; exact (norm_sub_le _ _).trans h

/-! ## Complex `r` -/

theorem cc_re (H : HalfLengths) (i) (r : ℂ) (v : ℝ) : (H.cc i r v).re = (1 - v) * H.c0 i * (1 - th (H.a i) r ^ 2).re + v * H.frame.k := by
  have : H.cc i r v = ((1 - v) * H.c0 i : ℝ) * (1 - th (H.a i) r ^ 2) + (v * H.frame.k : ℝ) := by rw [cc, c0]; push_cast; ring
  rw [this, add_re, re_ofReal_mul, ofReal_re]

/-- The lower bound of `Re W` for complex `r`; `α` and `β` are the bounds at `v = 0` and `v = 1`. -/
theorem Sizes.low_r (S : H.Sizes i) {r : ℂ} (hr : r ∈ ellipse 0 1 2) {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) {e α β : ℝ} (ha : α ≤ H.frame.h ^ 2 * (H.x i / 4 - 1) * (29 / 100))
    (hb : β ≤ 1 / H.T - 9 / 16 * (H.frame.k ^ 2 * (H.x i / 4))) (he : e ^ 2 ≤ (1 - v) * α + v * β - v * (1 - v) * (9 / 64 * (H.x i / 4))) : e ^ 2 ≤ (H.trp i r v).W.re := by
  obtain ⟨_, f1, _, _, f4, f5, f6⟩ := th_ellipse (H.pos i) (H.le i) hr
  obtain ⟨_, _, _, _, p, _⟩ := ellipse_two hr
  have v0 := hv.1; have v1 := sub_nonneg.mpr hv.2; have y0 := S.y0
  obtain ⟨t, t1, _⟩ := S.ht
  have im : (H.ee i r).im = H.frame.h * H.t0 i * (th (H.a i) r).im - 2 * H.frame.k * r.im := by
    rw [ee, sub_im, im_ofReal_mul, im_ofReal_mul]; simp; ring
  have E : -(9 / 64) ≤ (H.ee i r ^ 2).re := by
    have b : |(H.ee i r).im| ≤ 3 / 8 := by
      refine le_trans ?_ f6
      rw [im]; have k0 := S.k0; have k1 := S.k1
      generalize (th (H.a i) r).im = q at *; generalize r.im = s at *; generalize H.frame.h * H.t0 i = w at *
      rcases le_total 0 s with hs | hs
      · rw [abs_of_nonneg hs] at f5 ⊢
        have q0 : 0 ≤ q := by
          rcases hs.eq_or_lt with h | h
          · rw [← h, mul_zero] at f5; exact (abs_nonpos_iff.mp f5).ge
          · exact nonneg_of_mul_nonneg_right f4 h
        have := (abs_le.mp f5).2
        have := mul_nonneg t q0; have := mul_le_mul t1 (abs_le.mp f5).2 q0 (by norm_num)
        exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
      · rw [abs_of_nonpos hs] at f5 ⊢
        have q0 : q ≤ 0 := by
          rcases hs.eq_or_lt with h | h
          · rw [h, neg_zero, mul_zero] at f5; exact (abs_nonpos_iff.mp f5).le
          · exact nonpos_of_mul_nonneg_right f4 h
        have := mul_nonneg t (neg_nonneg.mpr q0); have := mul_le_mul t1 (show -q ≤ 9 / 4 * -s by linarith [(abs_le.mp f5).1]) (neg_nonneg.mpr q0) (by norm_num)
        exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
    rw [pow_two, mul_re]
    have := pow_le_pow_left₀ (abs_nonneg _) b 2
    rw [sq_abs] at this
    nlinarith [mul_self_nonneg (H.ee i r).re]
  have w : (H.trp i r v).W = ((1 - v) * (H.frame.h ^ 2 * (H.x i / 4 - 1)) : ℝ) * (1 - th (H.a i) r ^ 2) + (v * (1 / H.T) : ℝ) + (v * (H.frame.k ^ 2 * H.x i) : ℝ) * (r * (1 - r)) +
      (v * (1 - v) * ((H.frame.h - H.frame.k) ^ 2 * (H.T - H.x i / 4)) : ℝ) + (v * (1 - v) * (H.x i / 4) : ℝ) * H.ee i r ^ 2 := by rw [trp_W]; push_cast; ring
  rw [w, add_re, add_re, add_re, add_re, re_ofReal_mul, re_ofReal_mul, re_ofReal_mul, ofReal_re, ofReal_re]
  have m1 := mul_le_mul_of_nonneg_left f1 (mul_nonneg v1 (mul_nonneg (sq_nonneg H.frame.h) (by linarith : 0 ≤ H.x i / 4 - 1)))
  have m2 := mul_le_mul_of_nonneg_left p (mul_nonneg v0 (mul_nonneg (sq_nonneg H.frame.k) (by linarith : 0 ≤ H.x i)))
  have m3 := mul_nonneg (mul_nonneg v0 v1) S.hk.2.2
  have m4 := mul_le_mul_of_nonneg_left E (mul_nonneg (mul_nonneg v0 v1) (by linarith : 0 ≤ H.x i / 4))
  have m5 := mul_le_mul_of_nonneg_left ha v1; have m6 := mul_le_mul_of_nonneg_left hb v0
  linarith

theorem Sizes.bounds_r (S : H.Sizes i) (hH : H.Long) {r : ℂ} (hr : r ∈ ellipse 0 1 2) {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) {e : ℝ} (he : e ^ 2 ≤ (H.trp i r v).W.re) :
    (H.trp i r v).Bounds 1 8 e (71 / 50) := by
  obtain ⟨_, _, f2, f3, _⟩ := th_ellipse (H.pos i) (H.le i) hr
  have v0 := hv.1; have v1 := sub_nonneg.mpr hv.2; have kp := H.frame.k_pos.le
  have r2 := two_sub (ellipse_two hr).1
  have n0 : ‖(v : ℂ)‖ ≤ v := by rw [norm_real, Real.norm_eq_abs, abs_of_nonneg v0]
  have n1 : ‖1 - (v : ℂ)‖ ≤ 1 - v := by rw [← ofReal_one, ← ofReal_sub, norm_real, Real.norm_eq_abs, abs_of_nonneg v1]
  have c := (S.c0_mem hH).1
  refine ⟨(S.z_le n1 n0 f3 r2).trans (by norm_num), ?_, S.v_le f3 r2, he, by norm_num⟩
  refine S.u_le (m := (1 - v) * (H.c0 i * (163 / 100)) + v * H.frame.k) ?_ ?_
  · exact S.cc_le hH n1 n0 f2
  · have y0 : 0 ≤ H.x i / 4 := by linarith [S.y0]
    refine (mul_le_mul_of_nonneg_right (convex_sq v1 v0) y0).trans ?_
    have a : (H.c0 i * (163 / 100)) ^ 2 * (H.x i / 4) ≤ 2 := by
      have e := H.ht_sq i
      have : (H.c0 i * (163 / 100)) ^ 2 * (H.x i / 4) = (163 / 200) ^ 2 * (H.a i ^ 2 * (H.frame.h ^ 2 * (H.x i / 4 - 1))) := by rw [← e, c0]; ring
      rw [this]
      have a2 : H.a i ^ 2 ≤ 3.0801 := by nlinarith [H.pos i, H.le i]
      have b2 : H.frame.h ^ 2 * (H.x i / 4 - 1) ≤ 20 / 21 * 1 := mul_le_mul S.h1 (by linarith [S.y1]) (by linarith [S.y0]) (by norm_num)
      have := mul_le_mul a2 b2 (mul_nonneg (sq_nonneg _) (by linarith [S.y0])) (by norm_num)
      linarith
    have b : H.frame.k ^ 2 * (H.x i / 4) ≤ 2 := by
      have := mul_le_mul (pow_le_pow_left₀ kp S.k1 2) S.y1 y0 (by norm_num); linarith
    have := mul_le_mul_of_nonneg_left a v1; have := mul_le_mul_of_nonneg_left b v0
    nlinarith

theorem Sizes.D_r (S : H.Sizes i) (hH : H.Long) {r : ℂ} (hr : r ∈ ellipse 0 1 2) {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) : 13 / 400 ≤ ‖(H.trp i r v).D‖ := by
  obtain ⟨_, f1, _⟩ := th_ellipse (H.pos i) (H.le i) hr
  refine le_trans (by norm_num) (S.D_ge (m := 0.0904) ?_)
  rw [cc_re]
  have a := mul_le_mul (S.c0_mem hH).1 f1 (by norm_num) (by linarith [(S.c0_mem hH).1])
  have b := mul_le_mul_of_nonneg_left a (sub_nonneg.mpr hv.2); have c := mul_le_mul_of_nonneg_left S.k0 hv.1
  nlinarith [hv.1, hv.2]

/-! ## Complex `v` -/

/-- The real `θ` on the square. -/
theorem th_square (H : HalfLengths) (i) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) : 1 / (H.x i / 4) ≤ 1 - Real.tanh (H.a i * (r - 1 / 2)) ^ 2 ∧
    1 - Real.tanh (H.a i * (r - 1 / 2)) ^ 2 ≤ 1 ∧ 0 ≤ (r - 1 / 2) * Real.tanh (H.a i * (r - 1 / 2)) ∧ |Real.tanh (H.a i * (r - 1 / 2))| ≤ 1.755 * |r - 1 / 2| := by
  have ap := H.pos i
  have ab : |r - 1 / 2| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hr.1], by linarith [hr.2]⟩
  refine ⟨?_, by linarith [sq_nonneg (Real.tanh (H.a i * (r - 1 / 2)))], ?_, ?_⟩
  · have e : H.x i / 4 = Real.cosh (H.a i / 2) ^ 2 := by
      have := Real.cosh_two_mul (H.a i / 2); rw [show 2 * (H.a i / 2) = H.a i by ring, Real.sinh_sq] at this; unfold x; linarith
    have q : 1 - Real.tanh (H.a i * (r - 1 / 2)) ^ 2 = 1 / Real.cosh (H.a i * (r - 1 / 2)) ^ 2 := by
      have c := Real.cosh_sq (H.a i * (r - 1 / 2)); have c0 := pow_ne_zero 2 (Real.cosh_pos (H.a i * (r - 1 / 2))).ne'
      rw [Real.tanh_eq_sinh_div_cosh, div_pow, eq_div_iff c0, sub_mul, div_mul_cancel₀ _ c0]; linarith
    rw [q, e]
    refine one_div_le_one_div_of_le (pow_pos (Real.cosh_pos _) 2) (pow_le_pow_left₀ (Real.cosh_pos _).le (Real.cosh_le_cosh.mpr ?_) 2)
    rw [abs_of_pos (by linarith : 0 < H.a i / 2), abs_mul, abs_of_pos ap]; nlinarith
  · rw [Real.tanh_eq_sinh_div_cosh, ← mul_div_assoc]
    refine div_nonneg ?_ (Real.cosh_pos _).le
    rcases le_total 0 (r - 1 / 2) with h | h
    · exact mul_nonneg h (Real.sinh_nonneg_iff.mpr (mul_nonneg ap.le h))
    · exact mul_nonneg_of_nonpos_of_nonpos h (Real.sinh_nonpos_iff.mpr (mul_nonpos_of_nonneg_of_nonpos ap.le h))
  · refine (tanh_abs_le _).trans ?_
    rw [abs_mul, abs_of_pos ap]; exact mul_le_mul_of_nonneg_right (H.le i) (abs_nonneg _)

/-- The numbers of the lower bound for complex `v`: `A`, `B`, `C` are the values at `v = 0`, `v = 1` and the square of the difference. -/
theorem low_v_num {A B C ξ g e : ℝ} (h0 : -(1 / 8) ≤ ξ) (h1 : ξ ≤ 9 / 8) (hg : -(9 / 64) ≤ g) (hC : 0 ≤ C) (f0 : e ≤ 9 / 8 * A - 1 / 8 * B - 9 / 64 * C)
    (f1 : e ≤ 9 / 8 * B - 1 / 8 * A - 9 / 64 * C) : e ≤ (1 - ξ) * A + ξ * B + g * C := by
  have a := mul_le_mul_of_nonneg_right hg hC
  have b := mul_le_mul_of_nonneg_left f0 (by linarith : 0 ≤ (9 / 8 - ξ) * (4 / 5)); have c := mul_le_mul_of_nonneg_left f1 (by linarith : 0 ≤ (ξ + 1 / 8) * (4 / 5))
  linarith

theorem Sizes.diff_le (S : H.Sizes i) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    (H.frame.h * H.t0 i * Real.tanh (H.a i * (r - 1 / 2)) - H.frame.k * (2 * r - 1)) ^ 2 ≤ (H.frame.k * (2 * r - 1)) ^ 2 := by
  obtain ⟨_, _, g3, g4⟩ := H.th_square i hr
  obtain ⟨t, t1, _⟩ := S.ht
  set q := Real.tanh (H.a i * (r - 1 / 2))
  have z : H.frame.h * H.t0 i * q * (H.frame.h * H.t0 i * q - 4 * H.frame.k * (r - 1 / 2)) ≤ 0 := by
    have k0 := S.k0
    generalize r - 1 / 2 = s at *; generalize H.frame.h * H.t0 i = m at *
    rcases le_total 0 s with hs | hs
    · rw [abs_of_nonneg hs] at g4
      have q0 : 0 ≤ q := by
        rcases hs.eq_or_lt with h | h
        · rw [← h, mul_zero] at g4; exact (abs_nonpos_iff.mp g4).ge
        · exact nonneg_of_mul_nonneg_right g3 h
      have := mul_le_mul t1 (abs_le.mp g4).2 q0 (by norm_num)
      exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg t q0) (by nlinarith)
    · rw [abs_of_nonpos hs] at g4
      have q0 : q ≤ 0 := by
        rcases hs.eq_or_lt with h | h
        · rw [h, neg_zero, mul_zero] at g4; exact (abs_nonpos_iff.mp g4).le
        · exact nonpos_of_mul_nonneg_right g3 h
      have := mul_le_mul t1 (show -q ≤ 1.755 * -s by linarith [(abs_le.mp g4).1]) (neg_nonneg.mpr q0) (by norm_num)
      exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos t q0) (by nlinarith)
  linarith

theorem trp_W_v (H : HalfLengths) (i) (r : ℝ) (v : ℂ) : (H.trp i r v).W =
    (1 - v) * (H.frame.h ^ 2 * (H.x i / 4 - 1) * (1 - Real.tanh (H.a i * (r - 1 / 2)) ^ 2) : ℝ) + v * (1 / H.T + H.frame.k ^ 2 * H.x i * (r * (1 - r)) : ℝ) +
      v * (1 - v) * ((H.frame.h - H.frame.k) ^ 2 * (H.T - H.x i / 4) +
        H.x i / 4 * (H.frame.h * H.t0 i * Real.tanh (H.a i * (r - 1 / 2)) - H.frame.k * (2 * r - 1)) ^ 2 : ℝ) := by
  rw [trp_W, ee, th_real]
  generalize Real.tanh (H.a i * (r - 1 / 2)) = q
  push_cast; ring

/-- The numbers behind `low_v`: `U` is `1/T`, `V` its square, `K = k² y`, `s = r (1 - r)`, `P = h² (y - 1)`, `q = 1 - θ²`, `D = (h - k)² (T - y)`, `F = y E²`. -/
theorem low_v_ends {U V K P q D F s y e : ℝ} (i1 : U ≤ 0.48781) (i2 : 3 / 8 ≤ U) (i3 : V ≤ 0.23796) (hK : K ≤ 1 / 4 * y) (K0 : 0 ≤ K) (y1 : y ≤ 2) (s0 : 0 ≤ s) (s1 : 0 ≤ 1 - 4 * s)
    (hD : D ≤ V) (hF : F ≤ K * (1 - 4 * s)) (A0 : P * (1 / y) ≤ P * q) (A1 : P * q ≤ 1) (he : e ≤ 4 / 25)
    (h : e ≤ 9 / 8 * (P * (1 / y)) - 0.0945 - 0.03516 * y) : e ≤ 9 / 8 * (P * q) - 1 / 8 * (U + 4 * K * s) - 9 / 64 * (D + F) ∧
    e ≤ 9 / 8 * (U + 4 * K * s) - 1 / 8 * (P * q) - 9 / 64 * (D + F) := by
  have a := mul_nonneg K0 s0; have b := mul_nonneg K0 s1
  constructor <;> linarith

theorem Sizes.low_v (S : H.Sizes i) {v : ℂ} (hv : v ∈ ellipse 0 1 2) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) {e : ℝ} (he : e ^ 2 ≤ 4 / 25)
    (h : e ^ 2 ≤ 9 / 8 * (H.frame.h ^ 2 * (H.x i / 4 - 1) * (1 / (H.x i / 4))) - 0.0945 - 0.03516 * (H.x i / 4)) : e ^ 2 ≤ (H.trp i r v).W.re := by
  obtain ⟨_, _, l, u, p, _⟩ := ellipse_two hv
  obtain ⟨g1, g2, _⟩ := H.th_square i hr
  have y0 := S.y0; have y1 := S.y1; have Tp := H.T_pos
  set q := Real.tanh (H.a i * (r - 1 / 2)) with hq
  set E := H.frame.h * H.t0 i * q - H.frame.k * (2 * r - 1) with hE
  have w := H.trp_W_v i r v
  rw [← hq, ← hE] at w
  rw [w, add_re, add_re, re_mul_ofReal, re_mul_ofReal, re_mul_ofReal, sub_re, one_re]
  -- the square of the difference
  have e1 : E ^ 2 ≤ (H.frame.k * (2 * r - 1)) ^ 2 := S.diff_le hr
  obtain ⟨c1, _, c3⟩ := S.hk
  have i1 : 1 / H.T ≤ 0.48781 := by rw [div_le_iff₀ Tp]; linarith [S.T0]
  have i2 : 3 / 8 ≤ 1 / H.T := by rw [le_div_iff₀ Tp]; linarith [H.T_le]
  have i3 : 1 / H.T ^ 2 ≤ 0.23796 := by
    rw [show 1 / H.T ^ 2 = (1 / H.T) ^ 2 by rw [div_pow, one_pow]]
    exact (pow_le_pow_left₀ (by linarith) i1 2).trans (by norm_num)
  have K : H.frame.k ^ 2 * (H.x i / 4) ≤ 1 / 4 * (H.x i / 4) := mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ H.frame.k_pos.le S.k1 2).trans_eq (by norm_num)) (by linarith)
  have K0 : 0 ≤ H.frame.k ^ 2 * (H.x i / 4) := mul_nonneg (sq_nonneg _) (by linarith)
  have rr : 0 ≤ r * (1 - r) := mul_nonneg hr.1 (sub_nonneg.mpr hr.2)
  have c4 : H.x i / 4 * E ^ 2 ≤ H.frame.k ^ 2 * (H.x i / 4) * (1 - 4 * (r * (1 - r))) :=
    (mul_le_mul_of_nonneg_left e1 (by linarith : 0 ≤ H.x i / 4)).trans_eq (by ring)
  have P : 0 ≤ H.frame.h ^ 2 * (H.x i / 4 - 1) := mul_nonneg (sq_nonneg _) (by linarith)
  have P1 : H.frame.h ^ 2 * (H.x i / 4 - 1) ≤ 1 := by
    have := mul_le_mul_of_nonneg_left (sub_le_sub_right S.yT 1) (sq_nonneg H.frame.h); rwa [H.hT] at this
  have q0 : 0 ≤ 1 - q ^ 2 := (one_div_pos.mpr (by linarith : 0 < H.x i / 4)).le.trans g1
  have C0 : 0 ≤ (H.frame.h - H.frame.k) ^ 2 * (H.T - H.x i / 4) + H.x i / 4 * E ^ 2 := add_nonneg c3 (mul_nonneg (by linarith) (sq_nonneg _))
  obtain ⟨n1, n2⟩ := low_v_ends i1 i2 i3 K K0 y1 rr (by nlinarith [sq_nonneg (2 * r - 1)]) c1 c4 (mul_le_mul_of_nonneg_left g1 P)
    ((mul_le_mul P1 g2 q0 zero_le_one).trans_eq (one_mul 1)) he h
  have b : 4 * (H.frame.k ^ 2 * (H.x i / 4)) * (r * (1 - r)) = H.frame.k ^ 2 * H.x i * (r * (1 - r)) := by ring
  rw [b] at n1 n2
  exact low_v_num l u p C0 n1 n2

theorem Sizes.bounds_v (S : H.Sizes i) (hH : H.Long) {v : ℂ} (hv : v ∈ ellipse 0 1 2) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) {e : ℝ} (he : e ^ 2 ≤ (H.trp i r v).W.re) :
    (H.trp i r v).Bounds (25 / 16) 8 e (161 / 100) := by
  obtain ⟨a, _⟩ := ellipse_two hv
  obtain ⟨g1, g2, _⟩ := H.th_square i hr
  have y0 := S.y0
  have o : ‖1 - th (H.a i) r ^ 2‖ ≤ 1 := by
    rw [th_real, ← ofReal_pow, ← ofReal_one, ← ofReal_sub, norm_real, Real.norm_eq_abs, abs_of_nonneg (le_trans (one_div_pos.mpr (by linarith)).le g1)]; exact g2
  have t1 : ‖th (H.a i) r‖ ≤ 1 := by rw [th_real, norm_real]; exact (Real.abs_tanh_lt_one _).le
  have r2 : ‖2 * (r : ℂ) - 1‖ ≤ 5 / 4 := by
    have : 2 * (r : ℂ) - 1 = (2 * r - 1 : ℝ) := by push_cast; ring
    rw [this, norm_real, Real.norm_eq_abs, abs_le]; constructor <;> linarith [hr.1, hr.2]
  refine ⟨(S.z_le le_rfl le_rfl t1 r2).trans ((pow_le_pow_left₀ (by positivity) ((add_comm _ _).trans_le a) 2).trans (by norm_num)), ?_, S.v_le t1 r2, he, by norm_num⟩
  have c := S.c0_mem hH
  refine S.u_le (m := 0.77) ((S.cc_le hH le_rfl le_rfl o).trans ?_) (by linarith [S.y1])
  have := mul_le_mul_of_nonneg_left (show H.c0 i * 1 ≤ 0.615 by linarith) (norm_nonneg (1 - v)); have := mul_le_mul_of_nonneg_left (show H.frame.k ≤ 0.615 by linarith [S.k1]) (norm_nonneg v)
  linarith

theorem Sizes.D_v (S : H.Sizes i) (hH : H.Long) {v : ℂ} (hv : v ∈ ellipse 0 1 2) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) : 1 / 20 ≤ ‖(H.trp i r v).D‖ := by
  obtain ⟨_, _, l, u, _⟩ := ellipse_two hv
  obtain ⟨g1, g2, _⟩ := H.th_square i hr
  obtain ⟨p, _, _⟩ := S.ht
  have y0 := S.y0; have y1 := S.y1; have c := S.c0_mem hH; have yp : 0 < H.x i / 4 := by linarith
  set q := 1 - Real.tanh (H.a i * (r - 1 / 2)) ^ 2
  have m : 0.18 ≤ H.c0 i * q := by
    have h2 : 0.264 * (H.x i / 4) ≤ H.frame.h * H.t0 i := by
      refine (abs_le_of_sq_le_sq' ?_ p).2
      refine le_of_mul_le_mul_right ?_ yp
      rw [H.ht_sq]
      refine le_trans ?_ (mul_le_mul_of_nonneg_right S.h0 (by linarith : 0 ≤ H.x i / 4 - 1))
      generalize H.x i / 4 = y at *
      nlinarith [mul_nonneg (sub_nonneg.mpr y0) (sub_nonneg.mpr y1), mul_nonneg (mul_nonneg (sub_nonneg.mpr y0) (sub_nonneg.mpr y1)) yp.le]
    have h3 : 0.18 * (H.x i / 4) ≤ H.c0 i := by have := mul_le_mul h2 (hH i) (by norm_num) p; unfold c0; linarith
    refine le_trans ?_ (mul_le_mul_of_nonneg_left g1 (by linarith))
    rw [mul_one_div, le_div_iff₀ yp]; exact h3
  have m' : H.c0 i * q ≤ 0.615 := by nlinarith
  refine le_trans (by norm_num) (S.D_ge (m := 0.14) ?_)
  have hq : (q : ℂ) = 1 - (Real.tanh (H.a i * (r - 1 / 2)) : ℂ) ^ 2 := by simp only [q]; rw [ofReal_sub, ofReal_one, ofReal_pow]
  have e : H.cc i r v = (1 - v) * (H.c0 i * q : ℝ) + v * (H.frame.k : ℝ) := by rw [cc, c0, th_real, ← hq]; push_cast; ring
  rw [e, add_re, re_mul_ofReal, re_mul_ofReal, sub_re, one_re]
  have k0 := S.k0; have k1 := S.k1
  nlinarith [mul_nonneg (sub_nonneg.mpr u) (sub_nonneg.mpr m), mul_nonneg (by linarith : 0 ≤ v.re + 1 / 8) (sub_nonneg.mpr k0)]

/-! ## The Bolza frame -/

theorem bolza_x (i) : bolza.x i = 2 * (2 + √2) := by
  change 2 * (Real.cosh (Real.arcosh (1 + √2)) + 1) = _
  rw [Real.cosh_arcosh (by linarith [Real.sqrt_nonneg 2])]; ring

theorem bolza_long : bolza.Long := fun i => by
  have s : 1.41 < √2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have c : Real.cosh 1.365 ≤ Real.cosh (bolza.a i) := by
    have := bolza_x i; unfold x at this; linarith [cosh_low.2]
  have := Real.cosh_le_cosh.mp c
  rwa [abs_of_pos (by norm_num), abs_of_pos (bolza.pos i)] at this

theorem bolza_y (i) : 1.70 ≤ bolza.x i / 4 ∧ bolza.x i / 4 ≤ 1.71 := by
  have s : 1.41 < √2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have s' : √2 < 1.415 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  rw [bolza_x]; constructor <;> linarith

theorem bolza_h : 25 / 32 ≤ bolza.frame.h ^ 2 := by
  have := bolza.hT; have := bolza_T; nlinarith [sq_nonneg bolza.frame.h]

/-- `1/T - 9/16 k² y` falls with `T`. -/
theorem edge_low (H : HalfLengths) {y t β : ℝ} (y0 : 0 ≤ y) (y1 : y ≤ 2) (ht : H.T ≤ t) (hb : β * t ^ 2 ≤ t - 9 / 16 * y * (t - 1)) (b0 : 0 ≤ β) : β ≤ 1 / H.T - 9 / 16 * (H.frame.k ^ 2 * y) := by
  have p := H.T_pos; have k := H.k_sq; have T1 := H.T_gt
  refine le_of_mul_le_mul_right ?_ (pow_pos p 2)
  have e : (1 / H.T - 9 / 16 * (H.frame.k ^ 2 * y)) * H.T ^ 2 = H.T - 9 / 16 * y * (H.T - 1) := by field_simp; linear_combination -9 * y * k
  rw [e]
  have tp : 0 < t := p.trans_le ht
  -- the quotient of the right side by `T²`
  refine le_of_mul_le_mul_right ?_ (pow_pos tp 2)
  have a := mul_le_mul_of_nonneg_right hb (sq_nonneg H.T)
  have c : 0 ≤ (t - H.T) * (H.T * t * (1 - 9 / 16 * y) + 9 / 16 * y * (H.T + t)) := by
    refine mul_nonneg (sub_nonneg.mpr ht) ?_
    have := mul_pos p tp
    nlinarith [mul_nonneg y0 (mul_nonneg p.le tp.le), mul_nonneg y0 (mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr T1.le)), mul_nonneg y0 p.le, mul_nonneg y0 tp.le,
      mul_nonneg (sub_nonneg.mpr y1) this.le, mul_nonneg y0 (sub_nonneg.mpr H.T_le)]
  linarith

/-! ## The extension and its bounds -/

/-- The extension of the integrand on the trapezoid `i`. -/
def trpExt (H : HalfLengths) (i : Fin 3) (r v : ℂ) : ℂ := (H.trp i r v).q (bolza.trp i r v) 1

theorem trpExt_real (H : HalfLengths) (i) {r v : ℝ} (hx : (r, v) ∈ closedSq) : H.trpExt i r v = (Program.q H.len (some i) (r, v) : ℂ) := by
  rw [trpExt, trp_real, trp_real]; exact_mod_cast H.cols_q (some i) hx

theorem Long.low_r (hH : H.Long) (i) {r : ℂ} (hr : r ∈ ellipse 0 1 2) {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) :
    (1 / 4) ^ 2 ≤ (H.trp i r v).W.re ∧ (17 / 50) ^ 2 ≤ (bolza.trp i r v).W.re := by
  have S := hH.sizes i; have B := bolza_long.sizes i; obtain ⟨_, b1⟩ := bolza_y i; have v0 := hv.1; have v1 := sub_nonneg.mpr hv.2
  have y0 := S.y0; have y1 := S.y1
  refine ⟨S.low_r hr hv (α := 0.174 * (H.x i / 4 - 1)) (β := 3 / 8 - 135 / 1024 * (H.x i / 4)) ?_ (H.edge_low (by linarith) y1 H.T_le (by linarith) (by linarith)) ?_,
    B.low_r hr hv (α := 0.1585) (β := 0.2017) ?_ (bolza.edge_low (by linarith) (by linarith) bolza_T (by linarith) (by norm_num)) ?_⟩
  · have := mul_le_mul_of_nonneg_right S.h0 (by linarith : 0 ≤ H.x i / 4 - 1); linarith
  · generalize H.x i / 4 = y at *
    have a0 : (1 / 4 : ℝ) ^ 2 ≤ (1 - v) * (0.174 * (1.54 - 1)) + v * (3 / 8 - 135 / 1024 * 1.54) - v * (1 - v) * (9 / 64 * 1.54) := by nlinarith [sq_nonneg (v - 0.32)]
    have a1 : (1 / 4 : ℝ) ^ 2 ≤ (1 - v) * (0.174 * (2 - 1)) + v * (3 / 8 - 135 / 1024 * 2) - v * (1 - v) * (9 / 64 * 2) := by nlinarith [sq_nonneg (v - 0.61)]
    have c0 := mul_le_mul_of_nonneg_left a0 (sub_nonneg.mpr y1); have c1 := mul_le_mul_of_nonneg_left a1 (sub_nonneg.mpr y0)
    linarith
  · have := mul_le_mul bolza_h (show 0.7 ≤ bolza.x i / 4 - 1 by linarith) (by norm_num) (sq_nonneg _); linarith
  · have := mul_le_mul_of_nonneg_left b1 (mul_nonneg v0 v1)
    nlinarith [sq_nonneg (v - 0.41)]

theorem Long.ext_r (hH : H.Long) (i) {r : ℂ} (hr : r ∈ ellipse 0 1 2) {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) : ‖H.trpExt i r v‖ ≤ 3600000 := by
  have S := hH.sizes i; have B := bolza_long.sizes i; obtain ⟨a, b⟩ := hH.low_r i hr hv
  exact ((S.bounds_r hH hr hv a).q_le (B.bounds_r bolza_long hr hv b) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (S.D_r hH hr hv) norm_one.le).trans (by norm_num)

theorem Long.low_v (hH : H.Long) (i) {v : ℂ} (hv : v ∈ ellipse 0 1 2) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    (29 / 100) ^ 2 ≤ (H.trp i r v).W.re ∧ (2 / 5) ^ 2 ≤ (bolza.trp i r v).W.re := by
  have S := hH.sizes i; have B := bolza_long.sizes i; obtain ⟨b0, b1⟩ := bolza_y i
  have y0 := S.y0; have y1 := S.y1
  have num {h y η e : ℝ} (yp : 0 < y) (y1 : 1 ≤ y) (hh : η ≤ h) (q : (e + 0.0945 + 0.03516 * y) * y ≤ 9 / 8 * (η * (y - 1))) : e ≤ 9 / 8 * (h * (y - 1) * (1 / y)) - 0.0945 - 0.03516 * y := by
    have a := mul_le_mul_of_nonneg_right hh (sub_nonneg.mpr y1)
    have : e + 0.0945 + 0.03516 * y ≤ 9 / 8 * (h * (y - 1)) / y := by rw [le_div_iff₀ yp]; linarith
    have e : 9 / 8 * (h * (y - 1) * (1 / y)) = 9 / 8 * (h * (y - 1)) / y := by ring
    rw [e]; linarith
  refine ⟨S.low_v hv hr (by norm_num) (num (by linarith) (by linarith) S.h0 ?_), B.low_v hv hr (by norm_num) (num (by linarith) (by linarith) bolza_h ?_)⟩
  · nlinarith [mul_nonneg (sub_nonneg.mpr y0) (sub_nonneg.mpr y1)]
  · nlinarith [mul_nonneg (sub_nonneg.mpr b0) (sub_nonneg.mpr b1)]

theorem Long.ext_v (hH : H.Long) (i) {v : ℂ} (hv : v ∈ ellipse 0 1 2) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) : ‖H.trpExt i r v‖ ≤ 2500000 := by
  have S := hH.sizes i; have B := bolza_long.sizes i; obtain ⟨a, b⟩ := hH.low_v i hv hr
  exact ((S.bounds_v hH hv hr a).q_le (B.bounds_v bolza_long hv hr b) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (S.D_v hH hv hr) norm_one.le).trans (by norm_num)

theorem cosh_square (a r : ℝ) : cosh ((a : ℂ) * ((r : ℂ) - 1 / 2)) ≠ 0 := by
  have : (a : ℂ) * ((r : ℂ) - 1 / 2) = (a * (r - 1 / 2) : ℝ) := by push_cast; ring
  rw [this, ← ofReal_cosh, ofReal_ne_zero]; exact (Real.cosh_pos _).ne'

theorem trpExt_analytic (H : HalfLengths) (i) {r v : ℂ → ℂ} {w : ℂ} (hr : AnalyticAt ℂ r w) (hv : AnalyticAt ℂ v w) (h0 : cosh (H.a i * (r w - 1 / 2)) ≠ 0)
    (h0' : cosh (bolza.a i * (r w - 1 / 2)) ≠ 0) (a : 0 < (H.trp i (r w) (v w)).W.re) (b : 0 < (bolza.trp i (r w) (v w)).W.re) (d : 0 < ‖(H.trp i (r w) (v w)).D‖) :
    AnalyticAt ℂ (fun t => H.trpExt i (r t) (v t)) w :=
  analytic_q (ω := fun _ => 1) analyticAt_const (H.trp_analytic i hr hv h0) (bolza.trp_analytic i hr hv h0') a b (norm_pos_iff.mp d)

/-- **The slice of the trapezoid `i` in `r`.** -/
def Long.slice_r (hH : H.Long) (i) {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) : Slice (fun r => Program.q H.len (some i) (r, v)) 2 3600000 :=
  sliceOf (fun r => H.trpExt i r v) (fun _ hr => H.trpExt_real i ⟨hr, hv⟩)
    (fun _ hr => H.trpExt_analytic i analyticAt_id analyticAt_const (th_ellipse (H.pos i) (H.le i) hr).1 (th_ellipse (bolza.pos i) (bolza.le i) hr).1
      (lt_of_lt_of_le (by norm_num) (hH.low_r i hr hv).1) (lt_of_lt_of_le (by norm_num) (hH.low_r i hr hv).2) (lt_of_lt_of_le (by norm_num) ((hH.sizes i).D_r hH hr hv)))
    fun _ hr => hH.ext_r i hr hv

/-- **The slice of the trapezoid `i` in `v`.** -/
def Long.slice_v (hH : H.Long) (i) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) : Slice (fun v => Program.q H.len (some i) (r, v)) 2 2500000 :=
  sliceOf (fun v => H.trpExt i r v) (fun _ hv => H.trpExt_real i ⟨hr, hv⟩)
    (fun _ hv => H.trpExt_analytic i analyticAt_const analyticAt_id (cosh_square _ _) (cosh_square _ _)
      (lt_of_lt_of_le (by norm_num) (hH.low_v i hv hr).1) (lt_of_lt_of_le (by norm_num) (hH.low_v i hv hr).2) (lt_of_lt_of_le (by norm_num) ((hH.sizes i).D_v hH hv hr)))
    fun _ hv => hH.ext_v i hv hr

/-- The eight bounds. Their sum is `19300000`; the rule of order 23 permits `77309411328 / 3125` for an error of `10⁻⁶`. -/
def boundR : Option (Fin 3) → ℝ := fun s => s.elim 500000 fun _ => 3600000
def boundV : Option (Fin 3) → ℝ := fun s => s.elim 500000 fun _ => 2500000

def Long.sliceR (hH : H.Long) : ∀ s, ∀ v ∈ Icc (0 : ℝ) 1, Slice (fun r => Program.q H.len s (r, v)) 2 (boundR s)
  | none, _, hv => H.triangle_slice_r hv
  | some i, _, hv => hH.slice_r i hv
def Long.sliceV (hH : H.Long) : ∀ s, ∀ r ∈ Icc (0 : ℝ) 1, Slice (fun v => Program.q H.len s (r, v)) 2 (boundV s)
  | none, _, hr => H.triangle_slice_v hr
  | some i, _, hr => hH.slice_v i hr

theorem bound_sum : ∑ s, boundR s + ∑ s, boundV s = 19300000 := by
  simp only [Fintype.sum_option, Fin.sum_univ_three, boundR, boundV, Option.elim]; norm_num

/-- The hypothesis for the lengths of the program. -/
theorem long_iff (H : HalfLengths) : H.Long ↔ ∀ i, 2.73 ≤ H.len i :=
  forall_congr' fun i => by unfold len; constructor <;> intro h <;> linarith

/-- The order-23 rule applies on the entire supported length range once
the finite sum has the required margin. -/
theorem Long.lengthSum_le (hH : H.Long) (Q : Rule 23) {E : ℝ}
    (hE : programRule H.len Q Q ≤ E - 1 / 1000000) : lengthSum bolza H ≤ E := by
  have hR : ∀ s, 0 ≤ boundR s := by rintro (_ | _) <;> norm_num [boundR]
  have hV : ∀ s, 0 ≤ boundV s := by rintro (_ | _) <;> norm_num [boundV]
  exact lengthSum_le_of_rule23 H Q hR hV hH.sliceR hH.sliceV
    (by rw [bound_sum]; norm_num) hE

end HalfLengths
set_option maxHeartbeats 800000 in
open KYFiniteReplay.Analytic in
/-- On the supported cuff range, a finite order-23 enclosure gives the
length-energy inequality with the same block coefficients. -/
theorem lengthEnergy_le_eval_of_rule23_on_range (Q : Rule 23) (block : Block)
    (l : Theta.Lengths) (a : Coefficients)
    (hlower : ∀ i, 2.73 ≤ l.val i) (hupper : ∀ i, l.val i ≤ 3.51)
    (hRule : programRule l.val Q Q ≤ eval a.q (block.xi l) - 1 / 1000000) :
    lengthEnergy l.val ≤ eval a.q (block.xi l) := by
  let H := ofLen l.val l.property hupper
  have hLen : H.len = l.val := ofLen_len l.val l.property hupper
  have hLong : H.Long := (HalfLengths.long_iff H).2 (by rw [hLen]; exact hlower)
  have hSum : programRule H.len Q Q ≤ eval a.q (block.xi l) - 1 / 1000000 := by
    rw [hLen]
    exact hRule
  exact (lengthEnergy_eq l.val l.property hupper).le.trans (hLong.lengthSum_le Q hSum)

end Bolza.PaperSkeleton.IntegratedChart.LengthMap

#print axioms Bolza.PaperSkeleton.IntegratedChart.LengthMap.HalfLengths.Long.ext_r
#print axioms Bolza.PaperSkeleton.IntegratedChart.LengthMap.HalfLengths.Long.ext_v
#print axioms Bolza.PaperSkeleton.IntegratedChart.LengthMap.HalfLengths.trpExt_analytic
#print axioms Bolza.PaperSkeleton.IntegratedChart.LengthMap.HalfLengths.Long.slice_r
#print axioms Bolza.PaperSkeleton.IntegratedChart.LengthMap.HalfLengths.Long.slice_v
#print axioms Bolza.PaperSkeleton.IntegratedChart.LengthMap.HalfLengths.bound_sum
#print axioms Bolza.PaperSkeleton.IntegratedChart.LengthMap.HalfLengths.long_iff
#print axioms Bolza.PaperSkeleton.IntegratedChart.LengthMap.HalfLengths.Long.lengthSum_le
#print axioms Bolza.PaperSkeleton.IntegratedChart.LengthMap.lengthEnergy_le_eval_of_rule23_on_range
