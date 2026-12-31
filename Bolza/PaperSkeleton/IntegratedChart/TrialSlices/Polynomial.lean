/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.IntegratedChart.LengthSlice
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-! Complex polynomial values and gradients for the KY trial slices. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.IntegratedChart.TrialSlices.Polynomial

open LengthMap Complex
abbrev C2 := ℂ × ℂ

theorem nsq_add {p q : C2} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : nsq p ≤ a ^ 2) (hq : nsq q ≤ b ^ 2) : nsq (p + q) ≤ (a + b) ^ 2 := by
  have c : ‖p.1‖ * ‖q.1‖ + ‖p.2‖ * ‖q.2‖ ≤ a * b := by
    refine (abs_le_of_sq_le_sq' ?_ (mul_nonneg ha hb)).2
    calc _ ≤ nsq p * nsq q := by unfold nsq; nlinarith [sq_nonneg (‖p.1‖ * ‖q.2‖ - ‖p.2‖ * ‖q.1‖)]
      _ ≤ a ^ 2 * b ^ 2 := mul_le_mul hp hq (nsq_nonneg q) (sq_nonneg a)
      _ = _ := by ring
  have k1 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le p.1 q.1) 2; have k2 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le p.2 q.2) 2
  unfold nsq at *; change ‖p.1 + q.1‖ ^ 2 + ‖p.2 + q.2‖ ^ 2 ≤ _; nlinarith
theorem nsq_mul (c : ℂ) (p : C2) : nsq (c * p.1, c * p.2) = ‖c‖ ^ 2 * nsq p := by simp only [nsq, norm_mul]; ring
theorem nsq_pair {x y : ℂ} {p q : ℝ} (hx : ‖x‖ ≤ p) (hy : ‖y‖ ≤ q) : nsq (x, y) ≤ p ^ 2 + q ^ 2 :=
  add_le_add (pow_le_pow_left₀ (norm_nonneg _) hx 2) (pow_le_pow_left₀ (norm_nonneg _) hy 2)
theorem dotC_bound {p q : C2} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : nsq p ≤ a ^ 2) (hq : nsq q ≤ b ^ 2) : ‖dotC p q‖ ≤ a * b :=
  (abs_le_of_sq_le_sq' ((dotC_sq p q).trans ((mul_le_mul hp hq (nsq_nonneg q) (sq_nonneg a)).trans_eq (by ring))) (mul_nonneg ha hb)).2

def rotC (α β : ℝ) (p : C2) : C2 := (α * p.1 - β * p.2, β * p.1 + α * p.2)
theorem rotC_nsq {α β : ℝ} (h : α ^ 2 + β ^ 2 = 1) (p : C2) : nsq (rotC α β p) = nsq p := by
  simp only [nsq, rotC, ← normSq_eq_norm_sq, normSq_apply, add_re, add_im, sub_re, sub_im, re_ofReal_mul, im_ofReal_mul]
  linear_combination (p.1.re ^ 2 + p.1.im ^ 2 + p.2.re ^ 2 + p.2.im ^ 2) * h
theorem rotC_up (α β : ℝ) (p : ℝ × ℝ) : rotC α β (up p) = up (rot α β p) := by
  simp only [rotC, up, rot]; push_cast; rfl
theorem rotC_dot (α β : ℝ) (g w : C2) : dotC (rotC α (-β) g) w = dotC g (rotC α β w) := by simp only [dotC, rotC]; push_cast; ring

/-! ## Polynomials with their gradient -/

structure Pol where
  F : C2 → ℂ
  G : C2 → C2
namespace Pol
def X : Pol := ⟨fun z => z.1, fun _ => (1, 0)⟩
def Y : Pol := ⟨fun z => z.2, fun _ => (0, 1)⟩
def cst (c : ℝ) : Pol := ⟨fun _ => c, fun _ => (0, 0)⟩
def add (P Q : Pol) : Pol := ⟨fun z => P.F z + Q.F z, fun z => P.G z + Q.G z⟩
def sc (c : ℝ) (P : Pol) : Pol := ⟨fun z => c * P.F z, fun z => (c * (P.G z).1, c * (P.G z).2)⟩
def mul (P Q : Pol) : Pol := ⟨fun z => P.F z * Q.F z, fun z => (P.F z * (Q.G z).1, P.F z * (Q.G z).2) + (Q.F z * (P.G z).1, Q.F z * (P.G z).2)⟩
def rt (α β : ℝ) (P : Pol) : Pol := ⟨fun z => P.F (rotC α β z), fun z => rotC α (-β) (P.G (rotC α β z))⟩

/-- `P` is the polynomial `U` with its gradient, and it is analytic and continuous. -/
structure Fine (P : Pol) (U : ℝ × ℝ → ℝ) : Prop where
  re : ∀ p, ∃ L : ℝ × ℝ →L[ℝ] ℝ, HasFDerivAt U L p ∧ P.F (up p) = (U p : ℂ) ∧ ∀ w, dotC (P.G (up p)) (up w) = (L w : ℂ)
  an : ∀ {z : ℂ → C2} {w : ℂ}, AnalyticAt ℂ z w → AnalyticAt ℂ (fun t => P.F (z t)) w ∧ AnalyticAt ℂ (fun t => P.G (z t)) w
  co : Continuous P.F ∧ Continuous P.G

variable {P Q : Pol} {U V : ℝ × ℝ → ℝ}
theorem Fine.cg (h : P.Fine U) (e : ∀ q, U q = V q) : P.Fine V := (funext e : U = V) ▸ h
theorem fX : X.Fine fun p => p.1 := ⟨fun p => ⟨ContinuousLinearMap.fst ℝ ℝ ℝ, hasFDerivAt_fst, rfl, fun w => by simp [X, dotC, up]⟩, fun h => ⟨analyticAt_fst.comp h, analyticAt_const⟩, continuous_fst, continuous_const⟩
theorem fY : Y.Fine fun p => p.2 := ⟨fun p => ⟨ContinuousLinearMap.snd ℝ ℝ ℝ, hasFDerivAt_snd, rfl, fun w => by simp [Y, dotC, up]⟩, fun h => ⟨analyticAt_snd.comp h, analyticAt_const⟩, continuous_snd, continuous_const⟩
theorem fC (c : ℝ) : (cst c).Fine fun _ => c := ⟨fun p => ⟨0, hasFDerivAt_const c p, rfl, fun w => by simp [cst, dotC]⟩, fun _ => ⟨analyticAt_const, analyticAt_const⟩, continuous_const, continuous_const⟩
theorem an_scale {f : ℂ → ℂ} {g : ℂ → C2} {w : ℂ} (hf : AnalyticAt ℂ f w) (hg : AnalyticAt ℂ g w) : AnalyticAt ℂ (fun t => (f t * (g t).1, f t * (g t).2)) w :=
  (hf.mul (analyticAt_fst.comp hg)).prod (hf.mul (analyticAt_snd.comp hg))
theorem co_scale {X' : Type*} [TopologicalSpace X'] {f : X' → ℂ} {g : X' → C2} (hf : Continuous f) (hg : Continuous g) : Continuous fun t => (f t * (g t).1, f t * (g t).2) :=
  (hf.mul (continuous_fst.comp hg)).prodMk (hf.mul (continuous_snd.comp hg))
theorem Fine.add (h : P.Fine U) (h' : Q.Fine V) : (P.add Q).Fine fun p => U p + V p := by
  refine ⟨fun p => ?_, fun hz => ⟨(h.an hz).1.add (h'.an hz).1, (h.an hz).2.add (h'.an hz).2⟩, h.co.1.add h'.co.1, h.co.2.add h'.co.2⟩
  obtain ⟨L, d, a, b⟩ := h.re p; obtain ⟨M, d', a', b'⟩ := h'.re p
  refine ⟨L + M, d.add d', by simp only [Pol.add, a, a']; push_cast; rfl, fun w => ?_⟩
  have e : dotC ((P.add Q).G (up p)) (up w) = dotC (P.G (up p)) (up w) + dotC (Q.G (up p)) (up w) := by simp only [Pol.add, dotC, Prod.fst_add, Prod.snd_add]; ring
  rw [e, b, b', _root_.add_apply]; push_cast; rfl
theorem Fine.mul (h : P.Fine U) (h' : Q.Fine V) : (P.mul Q).Fine fun p => U p * V p := by
  refine ⟨fun p => ?_, fun hz => ⟨(h.an hz).1.mul (h'.an hz).1, (an_scale (h.an hz).1 (h'.an hz).2).add (an_scale (h'.an hz).1 (h.an hz).2)⟩, h.co.1.mul h'.co.1, (co_scale h.co.1 h'.co.2).add (co_scale h'.co.1 h.co.2)⟩
  obtain ⟨L, d, a, b⟩ := h.re p; obtain ⟨M, d', a', b'⟩ := h'.re p
  refine ⟨U p • M + V p • L, d.mul d', by simp only [Pol.mul, a, a']; push_cast; rfl, fun w => ?_⟩
  have e : dotC ((P.mul Q).G (up p)) (up w) = P.F (up p) * dotC (Q.G (up p)) (up w) + Q.F (up p) * dotC (P.G (up p)) (up w) := by simp only [Pol.mul, dotC, Prod.fst_add, Prod.snd_add]; ring
  rw [e, b, b', a, a']; simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]; push_cast; rfl
theorem Fine.sc (c : ℝ) (h : P.Fine U) : (P.sc c).Fine fun p => c * U p := by
  refine ⟨fun p => ?_, fun hz => ⟨analyticAt_const.mul (h.an hz).1, an_scale analyticAt_const (h.an hz).2⟩, continuous_const.mul h.co.1, co_scale continuous_const h.co.2⟩
  obtain ⟨L, d, a, b⟩ := h.re p
  refine ⟨c • L, d.const_mul c, by simp only [Pol.sc, a]; push_cast; rfl, fun w => ?_⟩
  have e : dotC ((P.sc c).G (up p)) (up w) = c * dotC (P.G (up p)) (up w) := by simp only [Pol.sc, dotC]; ring
  rw [e, b]; simp only [_root_.smul_apply, smul_eq_mul]; push_cast; rfl
def rotL (α β : ℝ) : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  (α • ContinuousLinearMap.fst ℝ ℝ ℝ - β • ContinuousLinearMap.snd ℝ ℝ ℝ).prod (β • ContinuousLinearMap.fst ℝ ℝ ℝ + α • ContinuousLinearMap.snd ℝ ℝ ℝ)
theorem rotL_apply (α β : ℝ) (p : ℝ × ℝ) : rotL α β p = rot α β p := by simp [rotL, rot]
theorem an_rot (α β : ℝ) {z : ℂ → C2} {w : ℂ} (h : AnalyticAt ℂ z w) : AnalyticAt ℂ (fun t => rotC α β (z t)) w :=
  ((analyticAt_const.mul (analyticAt_fst.comp h)).sub (analyticAt_const.mul (analyticAt_snd.comp h))).prod ((analyticAt_const.mul (analyticAt_fst.comp h)).add (analyticAt_const.mul (analyticAt_snd.comp h)))
theorem co_rot (α β : ℝ) : Continuous (rotC α β) := by unfold rotC; fun_prop
theorem Fine.rt (α β : ℝ) (h : P.Fine U) : (P.rt α β).Fine fun p => U (rot α β p) := by
  refine ⟨fun p => ?_, fun hz => ⟨(h.an (an_rot α β hz)).1, an_rot α (-β) (h.an (an_rot α β hz)).2⟩, h.co.1.comp (co_rot α β), (co_rot α (-β)).comp (h.co.2.comp (co_rot α β))⟩
  obtain ⟨L, d, a, b⟩ := h.re (rot α β p)
  have r : HasFDerivAt (rot α β) (rotL α β) p := by
    have := (rotL α β).hasFDerivAt (x := p); rwa [show (⇑(rotL α β)) = rot α β from funext (rotL_apply α β)] at this
  refine ⟨L.comp (rotL α β), d.comp p r, by simp only [Pol.rt, rotC_up, a], fun w => ?_⟩
  simp only [Pol.rt]; rw [rotC_dot, rotC_up, rotC_up, b, ContinuousLinearMap.comp_apply, rotL_apply]

/-- bounds of the value and of the gradient on the ball `nsq z ≤ R²` -/
structure Le (P : Pol) (R a g : ℝ) : Prop where
  g0 : 0 ≤ g
  F : ∀ z, nsq z ≤ R ^ 2 → ‖P.F z‖ ≤ a
  G : ∀ z, nsq z ≤ R ^ 2 → nsq (P.G z) ≤ g ^ 2
variable {R a g a' g' : ℝ}
theorem Le.a0 (h : P.Le R a g) : 0 ≤ a := (norm_nonneg _).trans (h.F (0, 0) (by simp [nsq]; positivity))
theorem Le.mono (h : P.Le R a g) (ha : a ≤ a') (hg : g ≤ g') : P.Le R a' g' := ⟨h.g0.trans hg, fun z hz => (h.F z hz).trans ha, fun z hz => (h.G z hz).trans (pow_le_pow_left₀ h.g0 hg 2)⟩
theorem Le.rt {α β : ℝ} (e : α ^ 2 + β ^ 2 = 1) (h : P.Le R a g) : (P.rt α β).Le R a g :=
  ⟨h.g0, fun z hz => h.F _ (by rwa [rotC_nsq e]), fun z hz => by
    change nsq (rotC α (-β) _) ≤ _; rw [rotC_nsq (by rw [neg_sq]; exact e)]; exact h.G _ (by rwa [rotC_nsq e])⟩
theorem Le.mul (h : P.Le R a g) (h' : Q.Le R a' g') : (P.mul Q).Le R (a * a') (a * g' + a' * g) := by
  have s {c : ℂ} {p : C2} {x y : ℝ} (hc : ‖c‖ ≤ x) (hp : nsq p ≤ y ^ 2) : nsq (c * p.1, c * p.2) ≤ (x * y) ^ 2 := by
    rw [nsq_mul, mul_pow]; exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hc 2) hp (nsq_nonneg _) (sq_nonneg _)
  exact ⟨add_nonneg (mul_nonneg h.a0 h'.g0) (mul_nonneg h'.a0 h.g0), fun z hz => by
    change ‖P.F z * Q.F z‖ ≤ _; rw [norm_mul]; exact mul_le_mul (h.F z hz) (h'.F z hz) (norm_nonneg _) h.a0,
    fun z hz => nsq_add (mul_nonneg h.a0 h'.g0) (mul_nonneg h'.a0 h.g0) (s (h.F z hz) (h'.G z hz)) (s (h'.F z hz) (h.G z hz))⟩
end Pol

end Bolza.PaperSkeleton.IntegratedChart.TrialSlices.Polynomial
