/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.IntegratedChart.LengthTaylor.Model
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! One block of the finite comparison: `cosh`, `sinh`, the models that depend on the half-lengths only, the rows, and the comparison with a quadratic polynomial. -/
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Bolza.PaperSkeleton.IntegratedChart.LengthTaylor
open Finset

variable {ξ : Fin 3 → ℝ}
/-- model of scale `2^40` and degree `D` -/
def M (ξ : Fin 3 → ℝ) (D : ℕ) (p : Mo) (f : ℝ) : Prop := Sem ξ (2 ^ 40) p f ∧ p.a.length = D + 1

theorem B_eq' : (B : ℤ) = 2 ^ 512 := by rw [B_eq, Nat.cast_pow, Nat.cast_ofNat]
theorem absd (a : ℝ) {d : ℝ} (h : 0 < d) : |a / d| = |a| / d := by rw [abs_div, abs_of_pos h]
theorem p40 : (0 : ℝ) < 2 ^ 40 := by positivity
theorem fac_eq (k : ℕ) : fac k = k.factorial := by induction k with | zero => rfl | succ k ih => rw [fac, ih, Nat.factorial_succ]
/-- truncated exponential series -/
noncomputable def ex (n : ℕ) (x : ℝ) : ℝ := ∑ m ∈ range n, x ^ m / m.factorial
theorem expS_eq (a : ℤ) (k : ℕ) : (expS a k : ℝ) = k.factorial * 2 ^ (40 * k) * ex (k + 1) (a / 2 ^ 40) := by
  induction k with
  | zero => simp [expS, ex]
  | succ k ih =>
    rw [expS, ex, sum_range_succ, ← ex]; push_cast; rw [ih, Nat.factorial_succ]
    have := Nat.factorial_pos k; push_cast; rw [div_pow, ← pow_mul, show 40 * (k + 1) = 40 * k + 40 by ring, pow_add]; field_simp; ring
theorem ex_le {x : ℝ} (h : |x| ≤ 1) (n : ℕ) (hn : 0 < n) : |Real.exp x - ex n x| ≤ |x| ^ n * ((n + 1 : ℕ) / (n.factorial * n)) := by
  simpa [ex, Nat.succ_eq_add_one] using Real.exp_bound h hn
theorem ex18 {x : ℝ} (h : |x| ≤ 1) : |2 ^ 40 * Real.exp x - 2 ^ 40 * ex 18 x| ≤ 1 / 2 := by
  have a := ex_le h 18 (by norm_num)
  have b : |x| ^ 18 ≤ 1 := pow_le_one₀ (abs_nonneg _) h
  have k : (((18 + 1 : ℕ) : ℝ) / (Nat.factorial 18 * (18 : ℕ))) ≤ 1 / 2 ^ 41 := by norm_num [Nat.factorial]
  rw [← mul_sub, abs_mul, abs_of_pos (by positivity)]
  have : |x| ^ 18 * (((18 + 1 : ℕ) : ℝ) / (Nat.factorial 18 * (18 : ℕ))) ≤ 1 * (1 / 2 ^ 41) := mul_le_mul b k (by positivity) (by norm_num)
  calc _ ≤ (2 : ℝ) ^ 40 * (1 * (1 / 2 ^ 41)) := by gcongr; exact a.trans this
    _ = _ := by norm_num
theorem fl (a : ℤ) {d : ℕ} (h : 0 < d) : |(a : ℝ) / d - ((a / (d : ℤ) : ℤ) : ℝ)| ≤ 1 := by
  have p : (0 : ℝ) < d := by exact_mod_cast h
  have a1 : (a / (d : ℤ)) * d ≤ a := Int.ediv_mul_le _ (by exact_mod_cast h.ne')
  have a2 : a < (a / (d : ℤ) + 1) * d := Int.lt_ediv_add_one_mul_self _ (by exact_mod_cast h)
  have b1 : ((a / (d : ℤ) : ℤ) : ℝ) * d ≤ a := by exact_mod_cast a1
  have b2 : (a : ℝ) < ((a / (d : ℤ) : ℤ) + 1) * d := by exact_mod_cast a2
  have c1 := (le_div_iff₀ p).2 b1; have c2 := (div_lt_iff₀ p).2 b2
  rw [abs_le]; constructor <;> linarith

/-- the value list of a model in one variable -/
def vl (y : ℝ) : ℕ → List ℤ → List ℝ | _, [] => [] | t, x :: l => x * y ^ t :: vl y (t + 1) l
theorem slot_rep (i : Fin 3) (t : ℕ) (l : List ℤ) : Rep ξ t (slot i t l) (l.map Int.natAbs) (vl (ξ i) t l) := by
  induction l generalizing t with
  | nil => exact .nil _
  | cons x l ih =>
    refine .cons ?_ (ih _)
    refine ⟨[⟨x, if i = 0 then t else 0, if i = 1 then t else 0, if i = 2 then t else 0⟩], ?_, ?_, ?_, ?_⟩
    · fin_cases i <;> simp [Tm.deg]
    · rw [enc, ev_cons, ev_nil, add_zero, pow_mul, ← B_eq']; fin_cases i <;> simp [Tm.slot, wt, pow_mul, mul_comm]
    · simp [nrm]
    · rw [ev_cons, ev_nil, add_zero]; fin_cases i <;> simp [Tm.mo]
theorem slot_len (i t : ℕ) (l : List ℤ) : (slot i t l).length = l.length := by induction l generalizing t <;> simp_all [slot]
/-- the derivatives alternate -/
noncomputable def sr (F G z : ℝ) : ℕ → ℕ → ℝ | 0, _ => 0 | n + 1, t => F * z ^ t / t.factorial + sr G F z n (t + 1)
theorem hyL_len (i : ℕ) (b : ℤ) (n t : ℕ) (f g : ℤ) : (hyL i b n t f g).length = n := by induction n generalizing t f g <;> simp_all [hyL]
theorem hyL_ok (i : ℕ) {b f g : ℤ} {F G y : ℝ} (hy : |y| ≤ 1) (hb : |(b : ℝ)| ≤ 2 ^ 39) (hf : |2 ^ 40 * F - f| ≤ 2) (hg : |2 ^ 40 * G - g| ≤ 2) (n t : ℕ) :
    |(2 : ℝ) ^ 40 * sr F G (b / 2 ^ 40 * y) n t - (vl y t (hyL i b n t f g)).sum| ≤ 3 * (n : ℝ) := by
  induction n generalizing t f g F G with
  | zero => simp [sr, vl, hyL]
  | succ n ih =>
    have k := ih hg hf (t + 1)
    rw [sr, hyL, vl, List.sum_cons]
    have F0 : (0 : ℝ) < t.factorial := by exact_mod_cast Nat.factorial_pos t
    have F1 : (1 : ℝ) ≤ t.factorial := by exact_mod_cast Nat.factorial_pos t
    have e := fl (f * b ^ t) (d := fac t * 2 ^ (40 * t)) (by rw [fac_eq]; positivity)
    rw [fac_eq] at e ⊢
    set X : ℤ := f * b ^ t / ((t.factorial * 2 ^ (40 * t) : ℕ) : ℤ) with hX
    rw [Int.cast_mul, Int.cast_pow, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at e
    have bt : |((b : ℝ) / 2 ^ 40) ^ t / t.factorial| ≤ 1 := by
      rw [absd _ F0, div_le_one F0, abs_pow]
      refine (pow_le_one₀ (abs_nonneg _) ?_).trans F1
      rw [absd _ p40, div_le_one p40]; exact hb.trans (by norm_num)
    have yt : |y ^ t| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) hy
    have m : |2 ^ 40 * (F * (b / 2 ^ 40 * y) ^ t / t.factorial) - X * y ^ t| ≤ 3 := by
      rw [show 2 ^ 40 * (F * (b / 2 ^ 40 * y) ^ t / t.factorial) - X * y ^ t = ((2 ^ 40 * F - f) * ((b / 2 ^ 40) ^ t / t.factorial) + (f * b ^ t / (t.factorial * 2 ^ (40 * t)) - X)) * y ^ t by
        rw [mul_pow, div_pow, ← pow_mul]; field_simp; ring]
      rw [abs_mul]; refine (mul_le_of_le_one_right (abs_nonneg _) yt).trans ((abs_add_le _ _).trans ?_)
      rw [abs_mul]
      have := mul_le_mul hf bt (abs_nonneg _) (by norm_num)
      linarith
    rw [show 2 ^ 40 * (F * (b / 2 ^ 40 * y) ^ t / t.factorial + sr G F (b / 2 ^ 40 * y) n (t + 1)) - (X * y ^ t + (vl y (t + 1) (hyL i b n (t + 1) g f)).sum) =
      (2 ^ 40 * (F * (b / 2 ^ 40 * y) ^ t / t.factorial) - X * y ^ t) + (2 ^ 40 * sr G F (b / 2 ^ 40 * y) n (t + 1) - (vl y (t + 1) (hyL i b n (t + 1) g f)).sum) by ring]
    refine (abs_add_le _ _).trans ?_
    push_cast; linarith
theorem sr_cosh (X z : ℝ) (n t : ℕ) : sr (Real.cosh X) (Real.sinh X) z n t = (Real.exp X * ∑ m ∈ range n, z ^ (t + m) / (t + m).factorial + (-1) ^ t * (Real.exp (-X) * ∑ m ∈ range n, (-z) ^ (t + m) / (t + m).factorial)) / 2 ∧
    sr (Real.sinh X) (Real.cosh X) z n t = (Real.exp X * ∑ m ∈ range n, z ^ (t + m) / (t + m).factorial - (-1) ^ t * (Real.exp (-X) * ∑ m ∈ range n, (-z) ^ (t + m) / (t + m).factorial)) / 2 := by
  induction n generalizing t with
  | zero => simp [sr]
  | succ n ih =>
    obtain ⟨a, b⟩ := ih (t + 1)
    have s (w : ℝ) : ∑ m ∈ range (n + 1), w ^ (t + m) / (t + m).factorial = w ^ t / t.factorial + ∑ m ∈ range n, w ^ (t + 1 + m) / (t + 1 + m).factorial := by
      rw [sum_range_succ', add_comm]; congr 1; exact sum_congr rfl fun m _ => by rw [show t + (m + 1) = t + 1 + m by ring]
    have p : (-1 : ℝ) ^ t * (-z) ^ t = z ^ t := by rw [← mul_pow]; ring
    constructor
    · rw [sr, b, s, s, Real.cosh_eq, pow_succ]; linear_combination (-(Real.exp (-X)) / t.factorial / 2) * p
    · rw [sr, a, s, s, Real.sinh_eq, pow_succ]; linear_combination (Real.exp (-X) / t.factorial / 2) * p
private theorem exp_one_lt_eleven_fourths : Real.exp 1 < 11 / 4 := by
  have h := ex_le (x := 1) (by norm_num) 5 (by norm_num)
  norm_num [ex, Finset.sum_range_succ, Nat.factorial] at h
  linarith [(abs_le.mp h).2]

theorem exp_near {v w : ℝ} (hv : |v| ≤ 2) (d : |w - v| ≤ 8 / 2 ^ 40) : |Real.exp w - Real.exp v| ≤ 144 / 2 ^ 40 := by
  have a : |Real.exp (w - v) - 1| ≤ 2 * |w - v| := Real.abs_exp_sub_one_le (d.trans (by norm_num))
  have b : Real.exp v ≤ 9 := by
    refine (Real.exp_le_exp.2 (abs_le.1 hv).2).trans ?_
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith [exp_one_lt_eleven_fourths, Real.exp_pos 1]
  rw [show Real.exp w - Real.exp v = Real.exp v * (Real.exp (w - v) - 1) by rw [mul_sub, ← Real.exp_add]; ring_nf, abs_mul, abs_of_pos (Real.exp_pos v)]
  calc Real.exp v * |Real.exp (w - v) - 1| ≤ 9 * (2 * (8 / 2 ^ 40)) := by gcongr; exact a.trans (by gcongr)
    _ = 144 / 2 ^ 40 := by norm_num
theorem exp3 {x : ℝ} (h : |x| ≤ 1) : Real.exp x ≤ 3 := (Real.exp_le_exp.2 (abs_le.1 h).2).trans (by linarith [exp_one_lt_eleven_fourths])

/-- **`cosh` and `sinh` of a linear function of one variable.** -/
theorem hyp_ok (hξ : ∀ i, |ξ i| ≤ 1) {D : ℕ} (hD : D ≤ 5) (i : Fin 3) {x b : ℤ} {u : ℝ} (hu : |2 ^ 40 * u - (x + b * ξ i)| ≤ 8) {c : Mo → Mo → Bool} (hc : hyp D i x b c = true) :
    ∃ U V, c U V = true ∧ M ξ D U (Real.cosh u) ∧ M ξ D V (Real.sinh u) := by
  rw [hyp] at hc
  cases hh : (Nat.ble x.natAbs (2 ^ 40) && Nat.ble b.natAbs (2 ^ 39)) with
  | false => rw [hh, Bool.cond_false] at hc; exact absurd hc (by simp)
  | true =>
    rw [hh, Bool.cond_true] at hc
    rw [Bool.and_eq_true] at hh
    have hx : |(x : ℝ)| ≤ 2 ^ 40 := by have := ble_f hh.1; rw [← Int.cast_abs, ← Nat.cast_natAbs]; exact_mod_cast this
    have hb : |(b : ℝ)| ≤ 2 ^ 39 := by have := ble_f hh.2; rw [← Int.cast_abs, ← Nat.cast_natAbs]; exact_mod_cast this
    simp only [fZ_eq, fN_eq, fZs_eq, fM_eq] at hc
    set X : ℝ := x / 2 ^ 40 with hX
    set z : ℝ := b / 2 ^ 40 * ξ i with hz
    have X1 : |X| ≤ 1 := by rw [hX, absd _ p40, div_le_one p40]; exact hx
    have X1' : |-X| ≤ 1 := by rwa [abs_neg]
    have b1 : |(b : ℝ) / 2 ^ 40| ≤ 1 := by rw [absd _ p40, div_le_one p40]; exact hb.trans (by norm_num)
    have zb : |z| ≤ |(b : ℝ) / 2 ^ 40| := by rw [hz, abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (hξ i)
    have z1 : |z| ≤ 1 := zb.trans b1
    have z1' : |-z| ≤ 1 := by rwa [abs_neg]
    -- the values at the centre
    have e1 := ex18 X1; have e2 := ex18 X1'
    obtain ⟨FF, hFF⟩ : ∃ y : ℝ, y = ((Nat.factorial 17 : ℕ) : ℝ) * 2 ^ (40 * 17) := ⟨_, rfl⟩
    have N : ((2 * fac 17 * 2 ^ 680 : ℕ) : ℝ) = 2 * FF := by rw [hFF, fac_eq, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_assoc]
    have P : 0 < 2 * fac 17 * 2 ^ 680 := by rw [fac_eq]; positivity
    have F17 : FF ≠ 0 := by rw [hFF]; positivity
    have s1 : (expS x 17 : ℝ) = FF * ex 18 X := by rw [hFF]; exact expS_eq x 17
    have s2 : (expS (-x) 17 : ℝ) = FF * ex 18 (-X) := by have := expS_eq (-x) 17; rw [Int.cast_neg, neg_div] at this; rw [hFF]; exact this
    generalize expS x 17 = pp at hc s1
    generalize expS (-x) 17 = pm at hc s2
    generalize 2 * fac 17 * 2 ^ 680 = K at hc N P
    have f1 := fl ((pp + pm) * 2 ^ 40) P
    have f2 := fl ((pp - pm) * 2 ^ 40) P
    generalize hCC : (pp + pm) * 2 ^ 40 / (K : ℤ) = C at f1 hc
    generalize hSS : (pp - pm) * 2 ^ 40 / (K : ℤ) = S at f2 hc
    rw [N] at f1 f2
    rw [show (((pp + pm) * 2 ^ 40 : ℤ) : ℝ) / (2 * FF) = 2 ^ 40 * (ex 18 X + ex 18 (-X)) / 2 by push_cast; rw [s1, s2]; field_simp; norm_num] at f1
    rw [show (((pp - pm) * 2 ^ 40 : ℤ) : ℝ) / (2 * FF) = 2 ^ 40 * (ex 18 X - ex 18 (-X)) / 2 by push_cast; rw [s1, s2]; field_simp; norm_num] at f2
    have hC : |2 ^ 40 * Real.cosh X - C| ≤ 2 := by rw [Real.cosh_eq]; rw [abs_le] at *; constructor <;> linarith [e1.1, e1.2, e2.1, e2.2, f1.1, f1.2]
    have hS : |2 ^ 40 * Real.sinh X - S| ≤ 2 := by rw [Real.sinh_eq]; rw [abs_le] at *; constructor <;> linarith [e1.1, e1.2, e2.1, e2.2, f2.1, f2.2]
    -- the tail
    set τ : ℝ := |(b : ℝ) / 2 ^ 40| ^ (D + 1) * ((D + 1 + 1 : ℕ) / ((D + 1).factorial * (D + 1 : ℕ))) with hτ
    have t1 : |Real.exp z - ex (D + 1) z| ≤ τ := (ex_le z1 _ (by omega)).trans (by rw [hτ]; gcongr)
    have t2 : |Real.exp (-z) - ex (D + 1) (-z)| ≤ τ := (ex_le z1' _ (by omega)).trans (by rw [hτ, abs_neg]; gcongr)
    have dd : |u - (X + z)| ≤ 8 / 2 ^ 40 := by
      rw [show u - (X + z) = (2 ^ 40 * u - (x + b * ξ i)) / 2 ^ 40 by rw [hX, hz]; field_simp, absd _ p40]; gcongr
    have dd' : |-u - -(X + z)| ≤ 8 / 2 ^ 40 := by rw [show -u - -(X + z) = -(u - (X + z)) by ring, abs_neg]; exact dd
    have v2 : |X + z| ≤ 2 := (abs_add_le _ _).trans (by linarith)
    have g1 := exp_near v2 dd; have g2 := exp_near (by rwa [abs_neg]) dd'
    rw [neg_add, Real.exp_add] at g2; rw [Real.exp_add] at g1
    have x1 := exp3 X1; have x2 := exp3 X1'
    have h1 : |Real.exp X * Real.exp z - Real.exp X * ex (D + 1) z| ≤ 3 * τ := by rw [← mul_sub, abs_mul, abs_of_pos (Real.exp_pos _)]; gcongr
    have h2 : |Real.exp (-X) * Real.exp (-z) - Real.exp (-X) * ex (D + 1) (-z)| ≤ 3 * τ := by rw [← mul_sub, abs_mul, abs_of_pos (Real.exp_pos _)]; gcongr
    obtain ⟨r1, r2⟩ := sr_cosh X z (D + 1) 0
    simp only [zero_add, pow_zero, one_mul] at r1 r2
    rw [← ex, ← ex] at r1 r2
    have y1 := hyL_ok i (hξ i) hb hC hS (D + 1) 0
    have y2 := hyL_ok i (hξ i) hb hS hC (D + 1) 0
    rw [← hz, r1] at y1; rw [← hz, r2] at y2
    have D6 : (3 : ℝ) * ((D + 1 : ℕ) : ℝ) ≤ 18 := by
      have : ((D + 1 : ℕ) : ℝ) ≤ 6 := by exact_mod_cast (by omega : D + 1 ≤ 6)
      linarith
    -- the integer tail
    have T : (2 : ℝ) ^ 40 * (3 * τ) ≤ ((3 * (D + 2) * b.natAbs ^ (D + 1) / (fac (D + 1) * (D + 1) * 2 ^ (40 * D)) : ℕ) : ℝ) + 1 := by
      have q0 : 0 < fac (D + 1) * (D + 1) * 2 ^ (40 * D) := by rw [fac_eq]; positivity
      have q := Nat.lt_div_mul_add (a := 3 * (D + 2) * b.natAbs ^ (D + 1)) q0
      have q' : ((3 * (D + 2) * b.natAbs ^ (D + 1) : ℕ) : ℝ) ≤ (((3 * (D + 2) * b.natAbs ^ (D + 1) / (fac (D + 1) * (D + 1) * 2 ^ (40 * D)) : ℕ) : ℝ) + 1) * ((fac (D + 1) * (D + 1) * 2 ^ (40 * D) : ℕ) : ℝ) := by
        have := q.le; rw [show ∀ a b : ℕ, a * b + b = (a + 1) * b by intros; ring] at this; exact_mod_cast this
      rw [← div_le_iff₀ (by exact_mod_cast q0)] at q'
      refine le_trans (le_of_eq ?_) q'
      rw [hτ, fac_eq, absd _ p40, div_pow, ← pow_mul, show 40 * (D + 1) = 40 * D + 40 by ring, pow_add]
      push_cast [Nat.cast_natAbs, Int.cast_abs]; field_simp; ring
    refine ⟨_, _, hc, ⟨⟨_, slot_rep i 0 _, ?_⟩, ?_⟩, ⟨⟨_, slot_rep i 0 _, ?_⟩, ?_⟩⟩
    · dsimp only; rw [Nat.cast_add, Real.cosh_eq]
      rw [abs_le] at g1 g2 h1 h2 y1 ⊢
      constructor <;> push_cast at * <;> linarith [g1.1, g1.2, g2.1, g2.2, h1.1, h1.2, h2.1, h2.2, y1.1, y1.2]
    · dsimp only; rw [slot_len, hyL_len]
    · dsimp only; rw [Nat.cast_add, Real.sinh_eq]
      rw [abs_le] at g1 g2 h1 h2 y2 ⊢
      constructor <;> push_cast at * <;> linarith [g1.1, g1.2, g2.1, g2.2, h1.1, h1.2, h2.1, h2.2, y2.1, y2.2]
    · dsimp only; rw [slot_len, hyL_len]

theorem M.sc {D p f g} (h : M ξ D p f) (e : f = g) : M ξ D p g := e ▸ h
theorem M.sm1 (hξ : ∀ i, |ξ i| ≤ 1) {D p f} (z : ℤ) (h : M ξ D p f) : M ξ D (p.sm z 0) (z * f) := by
  refine ⟨?_, by rw [sm_len, h.2]⟩
  have := h.1.sm hξ (u := 1) (ρ := z) (t := z) (e := 0) (by simp); rwa [one_mul] at this
theorem addl {p q : Mo} {n : ℕ} (h : p.a.length = n) (h' : q.a.length = n) : (p.add q).a.length = n := by rw [Mo.add]; simp [addZ_length, h, h']
theorem M.add {D p q f g} (h : M ξ D p f) (h' : M ξ D q g) : M ξ D (p.add q) (f + g) := ⟨h.1.add h'.1 (by rw [h.2, h'.2]), by rw [Mo.add]; simp [addZ_length, h.2, h'.2]⟩
theorem M.sub (hξ : ∀ i, |ξ i| ≤ 1) {D p q f g} (h : M ξ D p f) (h' : M ξ D q g) : M ξ D (p.sub q) (f - g) := by
  have := h.add (h'.sm1 hξ (-1)); rw [Mo.sub]; exact this.sc (by push_cast; ring)
theorem M.neg (hξ : ∀ i, |ξ i| ≤ 1) {D p f} (h : M ξ D p f) : M ξ D (neg p) (-f) := (h.sm1 hξ (-1)).sc (by push_cast; ring)
theorem M.tr3 (hξ : ∀ i, |ξ i| ≤ 1) {D p f} (hD : 3 ≤ D) (h : M ξ D p f) : M ξ 3 (p.tr 4) f := ⟨h.1.tr hξ 4, by simp [Mo.tr, h.2]; omega⟩
theorem rep0 (j n : ℕ) : ∃ l, Rep ξ j (List.replicate n 0) (List.replicate n 0) l ∧ l.sum = 0 := by
  induction n generalizing j with
  | zero => exact ⟨[], .nil _, rfl⟩
  | succ n ih => obtain ⟨l, a, b⟩ := ih (j + 1); exact ⟨0 :: l, .cons (Lay.zero _) a, by simp [b]⟩
theorem cM_ok (D : ℕ) {z : ℤ} {e : ℕ} {f : ℝ} (h : |(2 : ℝ) ^ 40 * f - (z : ℝ)| ≤ (e : ℝ)) : M ξ D (cM D z e) f := by
  obtain ⟨l, a, b⟩ := rep0 (ξ := ξ) 1 D
  have k : Lay ξ 0 z z.natAbs z := by have := (Lay.one (ξ := ξ)).sm z; simpa using this
  exact ⟨⟨z :: l, .cons k a, by rw [List.sum_cons, b, add_zero]; exact h⟩, by simp [cM, one']⟩
theorem p1_ok (D : ℕ) : M ξ D (cM D (2 ^ 40) 0) 1 := cM_ok D (by push_cast; norm_num)
theorem m1_ok (D : ℕ) : M ξ D (cM D (-2 ^ 40) 0) (-1) := cM_ok D (by push_cast; norm_num)
theorem mn_ok (hξ : ∀ i, |ξ i| ≤ 1) {D p q f g} (h : M ξ D p f) (h' : M ξ D q g) {c : Mo → Bool} (hc : mn p q c = true) : ∃ r, c r = true ∧ M ξ D r (f * g) := by
  obtain ⟨r, a, b, l⟩ := norm_ok hξ (by norm_num) (h.1.mul hξ h'.1) hc
  exact ⟨r, a, b.cg (by ring), by rw [l, Mo.mul]; simp [lmZ_len, h.2, h'.2]⟩
/-- rounding with the shift `k` of a model of scale `2^(40+k)` -/
theorem nk_ok (hξ : ∀ i, |ξ i| ≤ 1) {D k p f} (hk : k ≤ 511) (h : Sem ξ (2 ^ (40 + k)) p f) (hl : p.a.length = D + 1) {c : Mo → Bool} (hc : norm k p c = true) : ∃ r, c r = true ∧ M ξ D r f := by
  obtain ⟨r, a, b, l⟩ := norm_ok hξ hk h hc
  exact ⟨r, a, b.cg (by rw [pow_add]; field_simp), by rw [l, hl]⟩
theorem invn_ok (hξ : ∀ i, |ξ i| ≤ 1) {D : ℕ} (hD : D = 3 ∨ D = 5) {p f} (h : M ξ D p f) {c : Mo → Bool} (hc : invn D p c = true) : ∃ r, c r = true ∧ M ξ D r (1 / f) ∧ 0 < f := by
  obtain ⟨q, a, b, l, p⟩ := inv_ok hξ hD (by norm_num) h.1 h.2 hc
  obtain ⟨r, a, b⟩ := nk_ok hξ (D := D) (by rcases hD with rfl | rfl <;> norm_num) (b.cg (s' := 2 ^ (40 + 40 * D)) (f' := 1 / f) (by ring)) l a
  exact ⟨r, a, b, p⟩
theorem isqn_ok (hξ : ∀ i, |ξ i| ≤ 1) {D : ℕ} (hD : D = 3 ∨ D = 5) {p f} (h : M ξ D p f) {c : Mo → Bool} (hc : isqn D p c = true) : ∃ r, c r = true ∧ M ξ D r (1 / √f) ∧ 0 < f := by
  rcases hD with rfl | rfl
  · obtain ⟨q, a, b, l, p⟩ := isq_ok hξ (.inl ⟨rfl, rfl⟩) (by norm_num) h.1 h.2 hc
    obtain ⟨r, a, b⟩ := nk_ok hξ (D := 3) (by norm_num) (b.cg (s' := 2 ^ (40 + 124)) (f' := 1 / √f) (by norm_num)) l a
    exact ⟨r, a, b, p⟩
  · obtain ⟨q, a, b, l, p⟩ := isq_ok hξ (.inr ⟨rfl, rfl⟩) (by norm_num) h.1 h.2 hc
    obtain ⟨r, a, b⟩ := nk_ok hξ (D := 5) (by norm_num) (b.cg (s' := 2 ^ (40 + 208)) (f' := 1 / √f) (by norm_num)) l a
    exact ⟨r, a, b, p⟩
theorem n0_ok (hξ : ∀ i, |ξ i| ≤ 1) {D p f} (h : M ξ D p f) {c : Mo → Bool} (hc : norm 0 p c = true) : ∃ r, c r = true ∧ M ξ D r f := nk_ok hξ (by norm_num) (by simpa using h.1) h.2 hc
/-- halving -/
theorem half_ok (hξ : ∀ i, |ξ i| ≤ 1) {D p f} (h : M ξ D p f) {c : Mo → Bool} (hc : norm 40 (p.sm (2 ^ 39) 0) c = true) : ∃ r, c r = true ∧ M ξ D r (f / 2) := by
  have := h.1.sm hξ (u := 2 ^ 39) (ρ := 1) (t := 2 ^ 39) (e := 0) (by push_cast; norm_num)
  exact nk_ok hξ (by norm_num) (this.cg (f' := f / 2) (by ring)) (by rw [sm_len, h.2]) hc
/-- `g f + k h` with a real factor `k` known to `4·2^-40` -/
theorem comb_ok (hξ : ∀ i, |ξ i| ≤ 1) {D p q f g} (h : M ξ D p f) (h' : M ξ D q g) {k : ℝ} {z : ℤ} (hz : |(2 : ℝ) ^ 40 * k - (z : ℝ)| ≤ 4) {c : Mo → Bool} (hc : norm 40 ((p.sm (2 ^ 40) 0).add (q.sm z 4)) c = true) : ∃ r, c r = true ∧ M ξ D r (f + k * g) := by
  have a := h.1.sm hξ (u := 2 ^ 40) (ρ := 1) (t := 2 ^ 40) (e := 0) (by push_cast; norm_num)
  have b := h'.1.sm hξ (u := 2 ^ 40) (ρ := k) (t := z) (e := 4) (by simpa using hz)
  have l : (p.sm (2 ^ 40) 0).a.length = D + 1 := by rw [sm_len, h.2]
  have l' : (q.sm z 4).a.length = D + 1 := by rw [sm_len, h'.2]
  exact nk_ok hξ (by norm_num) ((a.add b (by rw [l, l'])).cg (f' := f + k * g) (by ring)) (addl l l') hc
theorem combs_ok (hξ : ∀ i, |ξ i| ≤ 1) {D p q f g} (h : M ξ D p f) (h' : M ξ D q g) {k : ℝ} {z : ℤ} (hz : |(2 : ℝ) ^ 40 * k - (z : ℝ)| ≤ 4) {c : Mo → Bool} (hc : norm 40 ((p.sm (2 ^ 40) 0).sub (q.sm z 4)) c = true) : ∃ r, c r = true ∧ M ξ D r (f - k * g) := by
  have a := h.1.sm hξ (u := 2 ^ 40) (ρ := 1) (t := 2 ^ 40) (e := 0) (by push_cast; norm_num)
  have b := (h'.1.sm hξ (u := 2 ^ 40) (ρ := k) (t := z) (e := 4) (by simpa using hz)).sm hξ (u := 1) (ρ := -1) (t := -1) (e := 0) (by push_cast; norm_num)
  have l : (p.sm (2 ^ 40) 0).a.length = D + 1 := by rw [sm_len, h.2]
  have l' : ((q.sm z 4).sm (-1) 0).a.length = D + 1 := by rw [sm_len, sm_len, h'.2]
  rw [Mo.sub] at hc
  exact nk_ok hξ (by norm_num) (((a.add (b.cg (s' := 2 ^ 40 * 2 ^ 40) (f' := -(k * g)) (by ring)) (by rw [l, l'])).cg (f' := f - k * g) (by ring))) (addl l l') hc

/-- meaning of the shared models -/
structure Bl.ok (ξ : Fin 3 → ℝ) (L : Bl) (T : ℝ) : Prop where
  mT : M ξ 5 L.T T
  miT : M ξ 5 L.iT (1 / T)
  mka : M ξ 5 L.ka (1 - 1 / T)
  mh2 : M ξ 5 L.h2 (1 / (T - 1))
  mk2 : M ξ 5 L.k2 ((1 - 1 / T) * ((1 - 1 / T) * (1 / (T - 1))))
/-- `y T/√(y(T-y))` -/
noncomputable def ym (Y T : ℝ) : ℝ := Y * T * (1 / √(Y * (T - Y)))
noncomputable def zz (Y T : ℝ) : ℝ := ym Y T * (1 / (T - 1) * (T - Y))
/-- meaning of the models of one trapezoid; `g` stands for `a/2` -/
structure Tr.ok (ξ : Fin 3 → ℝ) (R : Tr) (Y T t0 g : ℝ) : Prop where
  mu : M ξ 3 R.W.1 (1 / (T - 1) * (Y - 1))
  mx4 : M ξ 3 R.W.2.1 (4 * ((1 - 1 / T) * ((1 - 1 / T) * (1 / (T - 1))) * Y))
  mhTT : M ξ 3 R.W.2.2.1 (1 / (T - 1) * (T - Y) * (1 / T * (1 / T)))
  mhY : M ξ 3 R.W.2.2.2 (1 / (T - 1) * Y)
  mE0 : M ξ 3 R.E.1 (2 * ym Y T - 2 * zz Y T)
  mE1 : M ξ 3 R.E.2.1 (4 * (zz Y T * (1 / T)))
  mE2 : M ξ 3 R.E.2.2 (-2 * (zz Y T * (1 / T) * (1 / T)))
  mK0 : M ξ 3 R.K.1 ((1 - 1 / T) * (2 * ym Y T - 2 * zz Y T))
  mK1 : M ξ 3 R.K.2.1 ((1 - 1 / T) * (4 * (zz Y T * (1 / T))))
  mK2 : M ξ 3 R.K.2.2 ((1 - 1 / T) * (-2 * (zz Y T * (1 / T) * (1 / T))))
  mytm : M ξ 3 R.b.1 (ym Y T)
  mbb : M ξ 3 R.b.2.1 (zz Y T * (1 - 1 / T))
  mtY : M ξ 3 R.b.2.2.1 (T * (1 / √(Y * (T - Y))) / 2 * Y)
  mcon : M ξ 3 R.b.2.2.2.1 (T * (1 / √(Y * (T - Y))) / 2 * (T - Y) * (1 / T * (1 / T)))
  myk : M ξ 3 R.b.2.2.2.2 (T * (1 / √(Y * (T - Y))) / 2 * Y * ((T - Y) * ((1 - 1 / T) * ((1 - 1 / T) * (1 / (T - 1))))))
  mt0 : M ξ 3 R.t.1 t0
  mta : M ξ 3 R.t.2 (t0 * g)

theorem trPre_ok (hξ : ∀ i, |ξ i| ≤ 1) {L : Bl} {T Y t0 g : ℝ} {mY mt ml : Mo} (hL : L.ok ξ T) (hY : M ξ 5 mY Y) (ht : M ξ 5 mt t0) (hg : M ξ 5 ml g) {c : Tr → Bool} (hc : trPre 5 L mY mt ml c = true) :
    ∃ R : Tr, c R = true ∧ R.ok ξ Y T t0 g ∧ 0 < Y * (T - Y) := by
  simp only [trPre, fT, fM_eq] at hc
  have Ty := hL.mT.sub hξ hY
  obtain ⟨_, hc, P⟩ := mn_ok hξ hY Ty hc
  obtain ⟨_, hc, im, pos⟩ := isqn_ok hξ (.inr rfl) P hc
  obtain ⟨_, hc, a⟩ := mn_ok hξ hY hL.mT hc
  obtain ⟨_, hc, ytm⟩ := mn_ok hξ a im hc
  obtain ⟨_, hc, hT⟩ := mn_ok hξ hL.mh2 Ty hc
  obtain ⟨_, hc, z⟩ := mn_ok hξ ytm hT hc
  obtain ⟨_, hc, z1⟩ := mn_ok hξ z hL.miT hc
  obtain ⟨_, hc, z2⟩ := mn_ok hξ z1 hL.miT hc
  obtain ⟨_, hc, E0⟩ := n0_ok hξ ((ytm.sm1 hξ 2).sub hξ (z.sm1 hξ 2)) hc
  have E1 := z1.sm1 hξ 4
  have E2 := z2.sm1 hξ (-2)
  obtain ⟨_, hc, K0⟩ := mn_ok hξ hL.mka E0 hc
  obtain ⟨_, hc, K1⟩ := mn_ok hξ hL.mka E1 hc
  obtain ⟨_, hc, K2⟩ := mn_ok hξ hL.mka E2 hc
  obtain ⟨_, hc, bb⟩ := mn_ok hξ z hL.mka hc
  obtain ⟨_, hc, a⟩ := mn_ok hξ hL.mT im hc
  obtain ⟨_, hc, tm⟩ := half_ok hξ a hc
  obtain ⟨_, hc, tY⟩ := mn_ok hξ tm hY hc
  obtain ⟨_, hc, a⟩ := mn_ok hξ tm Ty hc
  obtain ⟨_, hc, i2⟩ := mn_ok hξ hL.miT hL.miT hc
  obtain ⟨_, hc, con⟩ := mn_ok hξ a i2 hc
  obtain ⟨_, hc, a⟩ := mn_ok hξ Ty hL.mk2 hc
  obtain ⟨_, hc, yk⟩ := mn_ok hξ tY a hc
  obtain ⟨_, hc, u⟩ := mn_ok hξ hL.mh2 (hY.add (m1_ok 5)) hc
  obtain ⟨_, hc, hTT⟩ := mn_ok hξ hT i2 hc
  obtain ⟨_, hc, hY'⟩ := mn_ok hξ hL.mh2 hY hc
  obtain ⟨_, hc, a⟩ := mn_ok hξ hL.mk2 hY hc
  have x4 := a.sm1 hξ 4
  obtain ⟨_, hc, ta⟩ := mn_ok hξ ht hg hc
  have five : 3 ≤ 5 := by norm_num
  refine ⟨_, hc, ⟨(u.tr3 hξ five).sc ?_, (x4.tr3 hξ five).sc ?_, hTT.tr3 hξ five, hY'.tr3 hξ five, (E0.tr3 hξ five).sc ?_, (E1.tr3 hξ five).sc ?_, (E2.tr3 hξ five).sc ?_, (K0.tr3 hξ five).sc ?_, (K1.tr3 hξ five).sc ?_,
    (K2.tr3 hξ five).sc ?_, ytm.tr3 hξ five, bb.tr3 hξ five, tY.tr3 hξ five, con.tr3 hξ five, yk.tr3 hξ five, ht.tr3 hξ five, ta.tr3 hξ five⟩, pos⟩
  all_goals (try simp only [zz, ym]); push_cast; ring

noncomputable def th (u : ℝ) : ℝ := Real.sinh u * (1 / Real.cosh u)
/-- real values of one trapezoid row; `r` = node, `u = a (r - 1/2)`, `g = a/2` -/
noncomputable def rC0 (t0 g u : ℝ) : ℝ := t0 * g * (1 - th u * th u)
noncomputable def rE (T t0 r u : ℝ) : ℝ := t0 * th u - (2 * r - 1) * (1 - 1 / T)
noncomputable def rF (t0 r u : ℝ) : ℝ := (2 * r - 1) - t0 * th u
noncomputable def rW (Y T t0 r u : ℝ) : List ℝ :=
  [1 / (T - 1) * (Y - 1) * (1 - th u * th u), 1 / T + r * (1 - r) * (4 * ((1 - 1 / T) * ((1 - 1 / T) * (1 / (T - 1))) * Y)), 1 / (T - 1) * (T - Y) * (1 / T * (1 / T)) + 1 / (T - 1) * Y * (rE T t0 r u * rE T t0 r u)]
noncomputable def rX (Y T t0 g r u : ℝ) : List ℝ :=
  [rC0 t0 g u * (2 * ym Y T - 2 * zz Y T), rC0 t0 g u * (4 * (zz Y T * (1 / T))), rC0 t0 g u * (-2 * (zz Y T * (1 / T) * (1 / T))),
   (1 - 1 / T) * (2 * ym Y T - 2 * zz Y T), (1 - 1 / T) * (4 * (zz Y T * (1 / T))), (1 - 1 / T) * (-2 * (zz Y T * (1 / T) * (1 / T))),
   -ym Y T * rE T t0 r u, -(zz Y T * (1 - 1 / T)) * rF t0 r u, -(zz Y T * (1 - 1 / T)) * rF t0 r u * (1 / T)]
noncomputable def rB (Y T t0 r u : ℝ) : ℝ :=
  T * (1 / √(Y * (T - Y))) / 2 * Y * (rE T t0 r u * rE T t0 r u) + T * (1 / √(Y * (T - Y))) / 2 * (T - Y) * (1 / T * (1 / T)) -
    T * (1 / √(Y * (T - Y))) / 2 * Y * ((T - Y) * ((1 - 1 / T) * ((1 - 1 / T) * (1 / (T - 1))))) * (rF t0 r u * rF t0 r u)
noncomputable def trSum (Y T t0 g r u : ℝ) (nv : List Nv) : ℝ := (nv.map (trVal (rW Y T t0 r u) (rX Y T t0 g r u) [rC0 t0 g u, 1 - 1 / T] (rB Y T t0 r u))).sum

theorem near_mid {l y r' : ℝ} {cc rd r : ℤ} (hy : |y| ≤ 1) (h : |2 ^ 40 * l - (cc + rd * y)| ≤ 1) (hr : |2 ^ 40 * r' - r| ≤ 1) (h0 : 0 ≤ r') (h1 : r' ≤ 1) (l0 : |l| ≤ 4) :
    |2 ^ 40 * (l * (2 * r' - 1) / 4) - ((cc * (2 * r - 2 ^ 40) / 2 ^ 42 : ℤ) + (rd * (2 * r - 2 ^ 40) / 2 ^ 42 : ℤ) * y)| ≤ 8 := by
  have a := fl (cc * (2 * r - 2 ^ 40)) (d := 2 ^ 42) (by positivity)
  have b := fl (rd * (2 * r - 2 ^ 40)) (d := 2 ^ 42) (by positivity)
  rw [Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat] at a b
  generalize cc * (2 * r - 2 ^ 40) / 2 ^ 42 = A at a ⊢
  generalize rd * (2 * r - 2 ^ 40) / 2 ^ 42 = R at b ⊢
  simp only [Int.cast_mul, Int.cast_sub, Int.cast_pow, Int.cast_ofNat] at a b
  have b' : |((rd : ℝ) * (2 * r - 2 ^ 40) / 2 ^ 42 - R) * y| ≤ 1 := by rw [abs_mul]; exact mul_le_one₀' b (abs_nonneg _) hy
  have c1 : |(2 ^ 40 * l - (cc + rd * y)) * (2 * r' - 1)| ≤ 1 := by rw [abs_mul]; exact mul_le_one₀' h (abs_nonneg _) (by rw [abs_le]; constructor <;> linarith)
  have c2 : |(2 ^ 40 * r' - r) * l| ≤ 1 * 4 := by rw [abs_mul]; gcongr
  have c3 : |(2 ^ 40 * r' - r) * (2 ^ 40 * l - (cc + rd * y))| ≤ 1 := by rw [abs_mul]; exact mul_le_one₀' hr (abs_nonneg _) h
  have E : 2 ^ 40 * (l * (2 * r' - 1) / 4) - ((A : ℝ) + R * y) = ((cc : ℝ) * (2 * r - 2 ^ 40) / 2 ^ 42 - A) + ((rd : ℝ) * (2 * r - 2 ^ 40) / 2 ^ 42 - R) * y + (2 ^ 40 * l - (cc + rd * y)) * (2 * r' - 1) / 4 + (2 ^ 40 * r' - r) * l / 2 - (2 ^ 40 * r' - r) * (2 ^ 40 * l - (cc + rd * y)) / 2 ^ 41 := by ring
  rw [E]
  rw [abs_le] at *
  constructor <;> linarith [a.1, a.2, b'.1, b'.2, c1.1, c1.2, c2.1, c2.2, c3.1, c3.2]

theorem trR_ok (hξ : ∀ i, |ξ i| ≤ 1) (i : Fin 3) {cc rd r : ℤ} {ka iT : Mo} {R : Tr} {T Y t0 g l r' : ℝ} (hk : M ξ 3 ka (1 - 1 / T)) (hi : M ξ 3 iT (1 / T)) (hR : R.ok ξ Y T t0 g)
    (h : |2 ^ 40 * l - (cc + rd * ξ i)| ≤ 1) (l0 : |l| ≤ 4) (hr : |2 ^ 40 * r' - r| ≤ 1) (h0 : 0 ≤ r') (h1 : r' ≤ 1) {nd nv} (hn : List.Forall₂ Nd.ok nd nv) {c : Mo → Bool} (hc : trR i cc rd ka iT R r nd c = true) :
    ∃ s, c s = true ∧ M ξ 3 s (trSum Y T t0 g r' (l * (2 * r' - 1) / 4) nv) := by
  simp only [trR, fM_eq, fZ_eq] at hc
  have hρ : |(2 : ℝ) ^ 40 * (2 * r' - 1) - ((2 * r - 2 ^ 40 : ℤ) : ℝ)| ≤ 4 := by push_cast; rw [abs_le] at *; constructor <;> linarith [hr.1, hr.2]
  have hrr : |(2 : ℝ) ^ 40 * (r' * (1 - r')) - ((r * (2 ^ 40 - r) / 2 ^ 40 : ℤ) : ℝ)| ≤ 4 := by
    have a := fl (r * (2 ^ 40 - r)) (d := 2 ^ 40) (by positivity)
    rw [Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat] at a
    generalize r * (2 ^ 40 - r) / 2 ^ 40 = A at a ⊢
    simp only [Int.cast_mul, Int.cast_sub, Int.cast_pow, Int.cast_ofNat] at a
    have c1 : |(2 ^ 40 * r' - r) * (1 - 2 * r')| ≤ 1 := by rw [abs_mul]; exact mul_le_one₀' hr (abs_nonneg _) (by rw [abs_le]; constructor <;> linarith)
    have c2 : |(2 ^ 40 * r' - r) * (2 ^ 40 * r' - r)| ≤ 1 := by rw [abs_mul]; exact mul_le_one₀' hr (abs_nonneg _) hr
    rw [show (2 : ℝ) ^ 40 * (r' * (1 - r')) - A = ((r : ℝ) * (2 ^ 40 - r) / 2 ^ 40 - A) + (2 ^ 40 * r' - r) * (1 - 2 * r') + (2 ^ 40 * r' - r) * (2 ^ 40 * r' - r) / 2 ^ 40 by ring]
    rw [abs_le] at *; constructor <;> linarith [a.1, a.2, c1.1, c1.2, c2.1, c2.2]
  obtain ⟨ch, sh, hc, hch, hsh⟩ := hyp_ok hξ (D := 3) (by norm_num) i (near_mid (hξ i) h hr h0 h1 l0) hc
  generalize l * (2 * r' - 1) / 4 = u at *
  obtain ⟨_, hc, ic, -⟩ := invn_ok hξ (.inl rfl) hch hc
  obtain ⟨_, hc, th⟩ := mn_ok hξ hsh ic hc
  obtain ⟨_, hc, a⟩ := mn_ok hξ th th hc
  have q := (p1_ok (ξ := ξ) 3).sub hξ a
  obtain ⟨_, hc, p⟩ := mn_ok hξ hR.mt0 th hc
  obtain ⟨_, hc, c0⟩ := mn_ok hξ hR.mta q hc
  obtain ⟨_, hc, e⟩ := combs_ok hξ p hk hρ hc
  have f := (cM_ok (ξ := ξ) 3 hρ).sub hξ p
  obtain ⟨_, hc, ee⟩ := mn_ok hξ e e hc
  obtain ⟨_, hc, ff⟩ := mn_ok hξ f f hc
  obtain ⟨_, hc, a1⟩ := mn_ok hξ hR.mtY ee hc
  obtain ⟨_, hc, a2⟩ := mn_ok hξ hR.myk ff hc
  have b22 := (a1.add hR.mcon).sub hξ a2
  obtain ⟨_, hc, ba⟩ := mn_ok hξ (hR.mytm.neg hξ) e hc
  obtain ⟨_, hc, bb⟩ := mn_ok hξ (hR.mbb.neg hξ) f hc
  obtain ⟨_, hc, bc⟩ := mn_ok hξ bb hi hc
  obtain ⟨_, hc, c1⟩ := mn_ok hξ c0 hR.mE0 hc
  obtain ⟨_, hc, c2⟩ := mn_ok hξ c0 hR.mE1 hc
  obtain ⟨_, hc, c3⟩ := mn_ok hξ c0 hR.mE2 hc
  obtain ⟨_, hc, W0⟩ := mn_ok hξ hR.mu q hc
  obtain ⟨_, hc, W1⟩ := comb_ok hξ hi hR.mx4 hrr hc
  obtain ⟨_, hc, a3⟩ := mn_ok hξ hR.mhY ee hc
  have C := hR.mhTT.add a3
  obtain ⟨s, hc, ls, S, -⟩ := trRow_ok hξ (W := rW Y T t0 r' u) (X := rX Y T t0 g r' u) (C := [rC0 t0 g u, 1 - 1 / T]) (b := rB Y T t0 r' u)
    (.cons W0 (.cons W1 (.cons C .nil))) (.cons c1 (.cons c2 (.cons c3 (.cons hR.mK0 (.cons hR.mK1 (.cons hR.mK2 (.cons ba (.cons bb (.cons bc .nil))))))))) (.cons c0 (.cons hk .nil)) b22.1 b22.2 hn (zM_ok _).1 (zM_ok 1 (ξ := ξ)).2 hc
  obtain ⟨s, hc, S⟩ := nk_ok hξ (D := 3) (by norm_num) (S.cg (s' := 2 ^ (40 + 180)) (f' := trSum Y T t0 g r' u nv) (by rw [trSum, zero_add])) ls hc
  exact ⟨s, hc, S⟩

theorem tgR_ok (hξ : ∀ i, |ξ i| ≤ 1) {Wm Xm : List Mo} {W X : List ℝ} (hW : Ms ξ Wm W) (hX : Ms ξ Xm X) {nd nv} (hn : List.Forall₂ Nd.ok nd nv) {c : Mo → Bool} (hc : tgR Wm Xm nd c = true) :
    ∃ s, c s = true ∧ M ξ 3 s (nv.map (tgVal W X)).sum := by
  rw [tgR] at hc
  obtain ⟨s, hc, ls, S, -⟩ := tgRow_ok hξ hW hX hn (zM_ok _).1 (zM_ok 1 (ξ := ξ)).2 hc
  exact nk_ok hξ (D := 3) (by norm_num) (S.cg (s' := 2 ^ (40 + 180)) (f' := (nv.map (tgVal W X)).sum) (by rw [zero_add])) ls hc

/-- the quadratic polynomial of a list of ten integers -/
def qv (y : Fin 3 → ℝ) : List ℤ → ℝ
  | [a, b0, b1, b2, c00, c01, c02, c11, c12, c22] => a + b0 * y 0 + b1 * y 1 + b2 * y 2 + c00 * (y 0 * y 0) + c01 * (y 0 * y 1) + c02 * (y 0 * y 2) + c11 * (y 1 * y 1) + c12 * (y 1 * y 2) + c22 * (y 2 * y 2)
  | _ => 0
theorem tgt_ok (t : List ℤ) : M ξ 3 (tgt t) (qv ξ t / 2 ^ 40) := by
  unfold tgt
  split
  · rename_i a b0 b1 b2 c00 c01 c02 c11 c12 c22
    refine ⟨⟨[(a : ℝ), b0 * ξ 0 + b1 * ξ 1 + b2 * ξ 2, c00 * (ξ 0 * ξ 0) + c01 * (ξ 0 * ξ 1) + c02 * (ξ 0 * ξ 2) + c11 * (ξ 1 * ξ 1) + c12 * (ξ 1 * ξ 2) + c22 * (ξ 2 * ξ 2), 0], .cons ?_ (.cons ?_ (.cons ?_ (.cons (Lay.zero _) (.nil _)))), ?_⟩, rfl⟩
    · have := (Lay.one (ξ := ξ)).sm a; simpa using this
    · refine ⟨[⟨b0, 1, 0, 0⟩, ⟨b1, 0, 1, 0⟩, ⟨b2, 0, 0, 1⟩], by simp [Tm.deg], ?_, by simp [nrm, add_assoc], by simp [Tm.mo]; ring⟩
      simp only [enc, ev_cons, ev_nil, Tm.slot, B_eq', ← pow_mul]; norm_num; ring
    · refine ⟨[⟨c00, 2, 0, 0⟩, ⟨c01, 1, 1, 0⟩, ⟨c02, 1, 0, 1⟩, ⟨c11, 0, 2, 0⟩, ⟨c12, 0, 1, 1⟩, ⟨c22, 0, 0, 2⟩], by simp [Tm.deg], ?_, by simp [nrm, add_assoc], by simp [Tm.mo]; ring⟩
      simp only [enc, ev_cons, ev_nil, Tm.slot, B_eq', ← pow_mul]; norm_num; ring
    · simp only [qv, List.sum_cons, List.sum_nil]; rw [mul_div_cancel₀ _ (by positivity)]; simp; ring
  · rename_i h
    have : qv ξ t = 0 := by unfold qv; split <;> first | rfl | exact absurd rfl (h _ _ _ _ _ _ _ _ _ _)
    rw [this, zero_div]; exact zM_ok _
theorem fin_ok (hξ : ∀ i, |ξ i| ≤ 1) {p : Mo} {F : ℝ} {t : List ℤ} {m : ℤ} (h : M ξ 3 p F) (hc : fin m t p = true) : F ≤ (qv ξ t - m) / 2 ^ 40 := by
  obtain ⟨d, hc, ⟨l, a, b⟩, le⟩ := n0_ok hξ (h.sub hξ (tgt_ok t)) hc
  obtain ⟨da, dn, dr⟩ := d
  have hc := of_decide_eq_true hc
  dsimp only at a b hc le
  cases a with
  | nil => simp at le
  | @cons _ A N x a n l u r =>
    obtain rfl := u.const
    have w := (r.bd hξ).sum
    simp only [hd, List.drop_succ_cons, List.drop_zero, sumN_eq] at hc
    have hc' : (A : ℝ) + ((n.sum : ℕ) + dr) + m ≤ 0 := by
      have := (Int.cast_le (R := ℝ)).2 hc
      simpa only [Int.cast_add, Int.cast_natCast, Nat.cast_add, Int.cast_zero] using this
    rw [List.sum_cons] at b
    rw [le_div_iff₀ (by positivity)]
    have k : (2 : ℝ) ^ 40 * (F - qv ξ t / 2 ^ 40) = F * 2 ^ 40 - qv ξ t := by field_simp
    rw [k] at b
    linarith [(abs_le.1 b).2, (abs_le.1 w).2]

noncomputable def ch4 (l : ℝ) : ℝ := Real.cosh (l / 4) * Real.cosh (l / 4)
noncomputable def th4 (l : ℝ) : ℝ := Real.sinh (l / 4) * (1 / Real.cosh (l / 4))
/-- `Δ` and `T` in the squares `y_i` -/
noncomputable def dY (y0 y1 y2 : ℝ) : ℝ := 32 * (y0 * y1 + y1 * y2 + y2 * y0) - 16 * (y0 * y0 + y1 * y1 + y2 * y2)
noncomputable def tY (y0 y1 y2 : ℝ) : ℝ := 64 * (y0 * y1 * y2 * (1 / dY y0 y1 y2))
/-- the real half-length is near the integer data -/
def Ne (cc rd : ℤ) (y l : ℝ) : Prop := |2 ^ 40 * l - (cc + rd * y)| ≤ 1
theorem quarter {cc rd : ℤ} {y l : ℝ} (hy : |y| ≤ 1) (h : Ne cc rd y l) : |2 ^ 40 * (l / 4) - ((cc / 4 : ℤ) + (rd / 4 : ℤ) * y)| ≤ 9 / 4 := by
  have a := fl cc (d := 4) (by norm_num); have b := fl rd (d := 4) (by norm_num)
  rw [Nat.cast_ofNat, Nat.cast_ofNat] at a b
  generalize cc / 4 = A at a ⊢; generalize rd / 4 = R at b ⊢
  have b' : |((rd : ℝ) / 4 - R) * y| ≤ 1 := by rw [abs_mul]; exact mul_le_one₀' b (abs_nonneg _) hy
  rw [Ne] at h
  rw [show 2 ^ 40 * (l / 4) - ((A : ℝ) + R * y) = (2 ^ 40 * l - (cc + rd * y)) / 4 + (cc / 4 - A) + ((rd : ℝ) / 4 - R) * y by ring]
  rw [abs_le] at *; constructor <;> linarith [a.1, a.2, b'.1, b'.2, h.1, h.2]
theorem linM_ok {D : ℕ} (hD : 1 ≤ D) (i : Fin 3) {cc rd : ℤ} {l : ℝ} (h : |2 ^ 40 * (l / 4) - ((cc / 4 : ℤ) + (rd / 4 : ℤ) * ξ i)| ≤ 9 / 4) : M ξ D (linM D i cc rd) (l / 4) := by
  obtain ⟨m, a, b⟩ := rep0 (ξ := ξ) 2 (D - 1)
  have k : Lay ξ 0 (cc / 4) (cc / 4).natAbs ((cc / 4 : ℤ) : ℝ) := by have := (Lay.one (ξ := ξ)).sm (cc / 4); simpa using this
  have r := slot_rep (ξ := ξ) i 1 [rd / 4]
  have r' : Lay ξ 1 (rd / 4 * 2 ^ (512 * wt i)) (rd / 4).natAbs (((rd / 4 : ℤ) : ℝ) * ξ i) := by
    simp only [slot, vl, List.map_cons, List.map_nil, mul_one, pow_one] at r
    cases r with | cons u _ => exact u
  refine ⟨⟨_, .cons k (.cons r' a), ?_⟩, by simp only [linM, List.length_cons, List.length_replicate]; omega⟩
  rw [List.sum_cons, List.sum_cons, b, add_zero, linM]
  exact h.trans (by norm_num)

/-- meaning of the models that depend on the half-lengths only -/
theorem pre_ok (hξ : ∀ i, |ξ i| ≤ 1) {c0 c1 c2 rd : ℤ} {l : Fin 3 → ℝ} (h0 : Ne c0 rd (ξ 0) (l 0)) (h1 : Ne c1 rd (ξ 1) (l 1)) (h2 : Ne c2 rd (ξ 2) (l 2)) {c : Bl → Mo → (Mo × Mo × Mo) → (Mo × Mo × Mo) → Bool}
    (hc : pre 5 c0 c1 c2 rd c = true) : ∃ L iD y t, c L iD y t = true ∧ L.ok ξ (tY (ch4 (l 0)) (ch4 (l 1)) (ch4 (l 2))) ∧ M ξ 5 iD (1 / √(dY (ch4 (l 0)) (ch4 (l 1)) (ch4 (l 2)))) ∧
      (M ξ 5 y.1 (ch4 (l 0)) ∧ M ξ 5 y.2.1 (ch4 (l 1)) ∧ M ξ 5 y.2.2 (ch4 (l 2))) ∧ (M ξ 5 t.1 (th4 (l 0)) ∧ M ξ 5 t.2.1 (th4 (l 1)) ∧ M ξ 5 t.2.2 (th4 (l 2))) ∧
      0 < dY (ch4 (l 0)) (ch4 (l 1)) (ch4 (l 2)) ∧ 1 < tY (ch4 (l 0)) (ch4 (l 1)) (ch4 (l 2)) := by
  rw [pre] at hc
  have e : (9 : ℝ) / 4 ≤ 8 := by norm_num
  obtain ⟨C0, S0, hc, c0, s0⟩ := hyp_ok hξ (D := 5) le_rfl 0 ((quarter (hξ 0) h0).trans e) hc
  obtain ⟨C1, S1, hc, c1, s1⟩ := hyp_ok hξ (D := 5) le_rfl 1 ((quarter (hξ 1) h1).trans e) hc
  obtain ⟨C2, S2, hc, c2, s2⟩ := hyp_ok hξ (D := 5) le_rfl 2 ((quarter (hξ 2) h2).trans e) hc
  simp only [fM_eq] at hc
  obtain ⟨_, hc, y0⟩ := mn_ok hξ c0 c0 hc
  obtain ⟨_, hc, y1⟩ := mn_ok hξ c1 c1 hc
  obtain ⟨_, hc, y2⟩ := mn_ok hξ c2 c2 hc
  obtain ⟨_, hc, a, -⟩ := invn_ok hξ (.inr rfl) c0 hc
  obtain ⟨_, hc, t0⟩ := mn_ok hξ s0 a hc
  obtain ⟨_, hc, a, -⟩ := invn_ok hξ (.inr rfl) c1 hc
  obtain ⟨_, hc, t1⟩ := mn_ok hξ s1 a hc
  obtain ⟨_, hc, a, -⟩ := invn_ok hξ (.inr rfl) c2 hc
  obtain ⟨_, hc, t2⟩ := mn_ok hξ s2 a hc
  obtain ⟨_, hc, p⟩ := mn_ok hξ y0 y1 hc
  obtain ⟨_, hc, q⟩ := mn_ok hξ y1 y2 hc
  obtain ⟨_, hc, r⟩ := mn_ok hξ y2 y0 hc
  obtain ⟨_, hc, p'⟩ := mn_ok hξ y0 y0 hc
  obtain ⟨_, hc, q'⟩ := mn_ok hξ y1 y1 hc
  obtain ⟨_, hc, r'⟩ := mn_ok hξ y2 y2 hc
  obtain ⟨_, hc, P⟩ := mn_ok hξ p y2 hc
  obtain ⟨_, hc, De⟩ := n0_ok hξ ((((p.add q).add r).sm1 hξ 32).sub hξ (((p'.add q').add r').sm1 hξ 16)) hc
  have De := De.sc (g := dY (ch4 (l 0)) (ch4 (l 1)) (ch4 (l 2))) (by simp only [dY, ch4]; push_cast; ring)
  obtain ⟨_, hc, a, -⟩ := invn_ok hξ (.inr rfl) De hc
  obtain ⟨_, hc, a⟩ := mn_ok hξ P a hc
  have T := (a.sm1 hξ 64).sc (g := tY (ch4 (l 0)) (ch4 (l 1)) (ch4 (l 2))) (by simp only [tY, ch4]; push_cast; ring)
  obtain ⟨_, hc, iT, -⟩ := invn_ok hξ (.inr rfl) T hc
  obtain ⟨_, hc, ka⟩ := n0_ok hξ ((p1_ok 5).sub hξ iT) hc
  obtain ⟨_, hc, h2, T1⟩ := invn_ok hξ (.inr rfl) (T.add (m1_ok 5)) hc
  have h2 := h2.sc (g := 1 / (tY (ch4 (l 0)) (ch4 (l 1)) (ch4 (l 2)) - 1)) (by rw [← sub_eq_add_neg])
  obtain ⟨_, hc, a⟩ := mn_ok hξ ka h2 hc
  obtain ⟨_, hc, k2⟩ := mn_ok hξ ka a hc
  obtain ⟨_, hc, iD, D0⟩ := isqn_ok hξ (.inr rfl) De hc
  exact ⟨_, _, _, _, hc, ⟨T, iT, ka, h2, k2⟩, iD, ⟨y0, y1, y2⟩, ⟨t0, t1, t2⟩, D0, by linarith⟩

/-- the lists of the triangle; `δ = 1/√Δ` -/
noncomputable def k2R (T : ℝ) : ℝ := (1 - 1 / T) * ((1 - 1 / T) * (1 / (T - 1)))
noncomputable def gR (δ a b c : ℝ) : ℝ := a * (b + c - a) * (δ / 2)
noncomputable def tW (T x0 x1 x2 : ℝ) : List ℝ := [1 / T, k2R T * x0, k2R T * x2, k2R T * x1]
noncomputable def tX (T δ x0 x1 x2 : ℝ) : List ℝ :=
  let g0 := gR δ x0 x1 x2; let g1 := gR δ x1 x2 x0; let g2 := gR δ x2 x0 x1; let s := g0 + g2; let S := g0 + g2 + g1; let κ := 2 * δ * k2R T
  [2 * δ * x0, 2 * δ * x2, 2 * δ * x1, κ * g0 * g0, κ * g0 * g2, κ * g2 * g2, κ * g0 * s, κ * g2 * s, κ * g0 * S, κ * g2 * S, κ * s * s, κ * s * S, κ * S * S]
theorem fT4_ok (hξ : ∀ i, |ξ i| ≤ 1) {p f} (h : List.Forall₂ (M ξ 5) p f) {c : List Mo → Bool} (hc : fT4 p c = true) : ∃ q, c q = true ∧ Ms ξ q f := by
  induction h generalizing c with
  | nil => exact ⟨[], hc, .nil⟩
  | cons a _ ih => simp only [fT4, fT, fM_eq] at hc; obtain ⟨q, hc, m⟩ := ih hc; exact ⟨_, hc, .cons (a.tr3 hξ (by norm_num)) m⟩
theorem tgPre_ok (hξ : ∀ i, |ξ i| ≤ 1) {L : Bl} {T δ Y0 Y1 Y2 : ℝ} {iD y0 y1 y2 : Mo} (hL : L.ok ξ T) (hD : M ξ 5 iD δ) (h0 : M ξ 5 y0 Y0) (h1 : M ξ 5 y1 Y1) (h2 : M ξ 5 y2 Y2) {c : List Mo → List Mo → Bool}
    (hc : tgPre 5 L iD y0 y1 y2 c = true) : ∃ W X, c W X = true ∧ Ms ξ W (tW T (4 * Y0) (4 * Y1) (4 * Y2)) ∧ Ms ξ X (tX T δ (4 * Y0) (4 * Y1) (4 * Y2)) := by
  simp only [tgPre, fM_eq] at hc
  have x0 := h0.sm1 hξ 4; have x1 := h1.sm1 hξ 4; have x2 := h2.sm1 hξ 4
  obtain ⟨_, hc, hd⟩ := half_ok hξ hD hc
  have td := hD.sm1 hξ 2
  obtain ⟨_, hc, a⟩ := mn_ok hξ x0 ((x1.add x2).sub hξ x0) hc
  obtain ⟨_, hc, g0⟩ := mn_ok hξ a hd hc
  obtain ⟨_, hc, a⟩ := mn_ok hξ x1 ((x2.add x0).sub hξ x1) hc
  obtain ⟨_, hc, g1⟩ := mn_ok hξ a hd hc
  obtain ⟨_, hc, a⟩ := mn_ok hξ x2 ((x0.add x1).sub hξ x2) hc
  obtain ⟨_, hc, g2⟩ := mn_ok hξ a hd hc
  obtain ⟨_, hc, ik⟩ := mn_ok hξ td hL.mk2 hc
  have g02 := g0.add g2
  have g3 := g02.add g1
  obtain ⟨_, hc, X0⟩ := mn_ok hξ td x0 hc
  obtain ⟨_, hc, X2⟩ := mn_ok hξ td x2 hc
  obtain ⟨_, hc, X1⟩ := mn_ok hξ td x1 hc
  obtain ⟨_, hc, u0⟩ := mn_ok hξ ik g0 hc
  obtain ⟨_, hc, u2⟩ := mn_ok hξ ik g2 hc
  obtain ⟨_, hc, u02⟩ := mn_ok hξ ik g02 hc
  obtain ⟨_, hc, u3⟩ := mn_ok hξ ik g3 hc
  obtain ⟨_, hc, A00⟩ := mn_ok hξ u0 g0 hc
  obtain ⟨_, hc, A02⟩ := mn_ok hξ u0 g2 hc
  obtain ⟨_, hc, A22⟩ := mn_ok hξ u2 g2 hc
  obtain ⟨_, hc, H0⟩ := mn_ok hξ u0 g02 hc
  obtain ⟨_, hc, H2⟩ := mn_ok hξ u2 g02 hc
  obtain ⟨_, hc, I0⟩ := mn_ok hξ u0 g3 hc
  obtain ⟨_, hc, I2⟩ := mn_ok hξ u2 g3 hc
  obtain ⟨_, hc, J0⟩ := mn_ok hξ u02 g02 hc
  obtain ⟨_, hc, J1⟩ := mn_ok hξ u02 g3 hc
  obtain ⟨_, hc, J2⟩ := mn_ok hξ u3 g3 hc
  obtain ⟨_, hc, k0⟩ := mn_ok hξ hL.mk2 x0 hc
  obtain ⟨_, hc, k2⟩ := mn_ok hξ hL.mk2 x2 hc
  obtain ⟨_, hc, k1⟩ := mn_ok hξ hL.mk2 x1 hc
  obtain ⟨W, hc, w⟩ := fT4_ok hξ (.cons hL.miT (.cons k0 (.cons k2 (.cons k1 .nil)))) hc
  obtain ⟨X, hc, x⟩ := fT4_ok hξ (.cons X0 (.cons X2 (.cons X1 (.cons A00 (.cons A02 (.cons A22 (.cons H0 (.cons H2 (.cons I0 (.cons I2 (.cons J0 (.cons J1 (.cons J2 .nil))))))))))))) hc
  exact ⟨W, X, hc, w, x⟩

theorem eqZ_ok : ∀ {a b : List ℤ}, eqZ a b = true → a = b
  | [], [], _ => rfl
  | x :: a, y :: b, h => by
    rw [eqZ] at h; by_cases e : x = y
    · rw [decide_eq_true e, Bool.cond_true] at h; rw [e, eqZ_ok h]
    · rw [decide_eq_false e, Bool.cond_false] at h; exact absurd h (by simp)
  | [], _ :: _, h => by simp [eqZ] at h
  | _ :: _, [], h => by simp [eqZ] at h
theorem eqN_ok : ∀ {a b : List ℕ}, eqN a b = true → a = b
  | [], [], _ => rfl
  | x :: a, y :: b, h => by
    rw [eqN] at h
    cases e : Nat.beq x y with
    | true => rw [e, Bool.cond_true] at h; rw [Nat.eq_of_beq_eq_true e, eqN_ok h]
    | false => rw [e, Bool.cond_false] at h; exact absurd h (by simp)
  | [], _ :: _, h => by simp [eqN] at h
  | _ :: _, [], h => by simp [eqN] at h
theorem eqM_ok {p q : Mo} (h : eqM p q = true) : p = q := by
  rw [eqM] at h
  cases a : eqZ p.a q.a with
  | false => rw [a, Bool.cond_false] at h; exact absurd h (by simp)
  | true =>
    cases b : eqN p.n q.n with
    | false => rw [a, b, Bool.cond_true, Bool.cond_false] at h; exact absurd h (by simp)
    | true =>
      rw [a, b, Bool.cond_true, Bool.cond_true] at h
      cases p; cases q; have := eqZ_ok a; have := eqN_ok b; have := Nat.eq_of_beq_eq_true h; simp_all
theorem eqMs_ok : ∀ {a b : List Mo}, eqMs a b = true → a = b
  | [], [], _ => rfl
  | x :: a, y :: b, h => by
    rw [eqMs] at h
    cases e : eqM x y with
    | true => rw [e, Bool.cond_true] at h; rw [eqM_ok e, eqMs_ok h]
    | false => rw [e, Bool.cond_false] at h; exact absurd h (by simp)
  | [], _ :: _, h => by simp [eqMs] at h
  | _ :: _, [], h => by simp [eqMs] at h
theorem Bl.inj {L L' : Bl} (h : L.l = L'.l) : L = L' := by cases L; cases L'; simpa [Bl.l] using h
theorem Tr.inj {R R' : Tr} (h : R.l = R'.l) : R = R' := by
  obtain ⟨⟨a, b, c, d⟩, ⟨e, f, g⟩, ⟨i, j, k⟩, ⟨m, n, o, p, q⟩, ⟨r, s⟩⟩ := R; obtain ⟨⟨a', b', c', d'⟩, ⟨e', f', g'⟩, ⟨i', j', k'⟩, ⟨m', n', o', p', q'⟩, ⟨r', s'⟩⟩ := R'
  simpa [Tr.l, and_assoc] using h

/-- a table of trapezoid rows and its real nodes -/
def TabOk (tT : List (ℤ × List Nd)) (tR : List (ℝ × List Nv)) : Prop := List.Forall₂ (fun a b => |(2 : ℝ) ^ 40 * b.1 - (a.1 : ℝ)| ≤ 1 ∧ 0 ≤ b.1 ∧ b.1 ≤ 1 ∧ List.Forall₂ Nd.ok a.2 b.2) tT tR
/-- the sum of one trapezoid; `l` = half-length, `Y = cosh²(l/4)` -/
noncomputable def trF (T l : ℝ) (tR : List (ℝ × List Nv)) : ℝ := (tR.map fun b => trSum (ch4 l) T (th4 l) (l / 4) b.1 (l * (2 * b.1 - 1) / 4) b.2).sum
noncomputable def tgF (T δ x0 x1 x2 : ℝ) (gR : List (List Nv)) : ℝ := (gR.map fun b => (b.map (tgVal (tW T x0 x1 x2) (tX T δ x0 x1 x2))).sum).sum
theorem addAll_ok {S : List Mo} {f : List ℝ} (h : List.Forall₂ (M ξ 3) S f) {q : Mo} {g : ℝ} (hq : M ξ 3 q g) : M ξ 3 (addAll S q) (g + f.sum) := by
  induction h generalizing q g with
  | nil => simpa [addAll] using hq
  | cons a _ ih => rw [addAll, List.sum_cons, ← add_assoc]; exact ih (hq.add a)

/-- the checks of one trapezoid -/
structure TrC (i : Fin 3) (cc rd : ℤ) (L : Bl) (y t : Mo) (tT : List (ℤ × List Nd)) (S : List Mo) : Prop where
  R : ∃ R : Tr, trPre 5 L y t (linM 5 i cc rd) (fun R' => eqMs R'.l R.l) = true ∧ List.Forall₂ (fun a s => trR i cc rd (L.ka.tr 4) (L.iT.tr 4) R a.1 a.2 (fun p => eqM p s) = true) tT S
theorem TrC.ok (hξ : ∀ i, |ξ i| ≤ 1) {i : Fin 3} {cc rd : ℤ} {L : Bl} {y t : Mo} {tT : List (ℤ × List Nd)} {S : List Mo} (h : TrC i cc rd L y t tT S) {T l : ℝ} (hL : L.ok ξ T) (hy : M ξ 5 y (ch4 l)) (ht : M ξ 5 t (th4 l))
    (hl : Ne cc rd (ξ i) l) (l0 : |l| ≤ 4) {tR} (hT : TabOk tT tR) : ∃ f, List.Forall₂ (M ξ 3) S f ∧ f.sum = trF T l tR := by
  obtain ⟨R, h1, h2⟩ := h
  obtain ⟨R', e, r, -⟩ := trPre_ok hξ hL hy ht (linM_ok (by norm_num) i (quarter (hξ i) hl)) h1
  obtain rfl := Tr.inj (eqMs_ok e)
  have five : 3 ≤ 5 := by norm_num
  clear h1 e
  induction h2 generalizing tR with
  | nil => cases hT; exact ⟨[], .nil, rfl⟩
  | @cons a s tT S u _ ih =>
    cases hT with
    | cons v vs =>
      obtain ⟨f, k1, k2⟩ := ih vs
      obtain ⟨p, e, m⟩ := trR_ok hξ i (hL.mka.tr3 hξ five) (hL.miT.tr3 hξ five) r hl l0 v.1 v.2.1 v.2.2.1 v.2.2.2 u
      obtain rfl := eqM_ok e
      exact ⟨_, .cons m k1, by rw [List.sum_cons, k2, trF, trF, List.map_cons, List.sum_cons]⟩
/-- the checks of the triangle -/
structure TgC (L : Bl) (iD y0 y1 y2 : Mo) (gT : List (List Nd)) (S : List Mo) : Prop where
  W : ∃ W X : List Mo, tgPre 5 L iD y0 y1 y2 (fun W' X' => bif eqMs W' W then eqMs X' X else false) = true ∧ List.Forall₂ (fun a s => tgR W X a (fun p => eqM p s) = true) gT S
theorem TgC.ok (hξ : ∀ i, |ξ i| ≤ 1) {L : Bl} {iD y0 y1 y2 : Mo} {gT : List (List Nd)} {S : List Mo} (h : TgC L iD y0 y1 y2 gT S) {T δ Y0 Y1 Y2 : ℝ} (hL : L.ok ξ T) (hD : M ξ 5 iD δ) (h0 : M ξ 5 y0 Y0) (h1 : M ξ 5 y1 Y1) (h2 : M ξ 5 y2 Y2)
    {gR} (hT : List.Forall₂ (List.Forall₂ Nd.ok) gT gR) : ∃ f, List.Forall₂ (M ξ 3) S f ∧ f.sum = tgF T δ (4 * Y0) (4 * Y1) (4 * Y2) gR := by
  obtain ⟨W, X, e0, r⟩ := h
  obtain ⟨W', X', e, w, x⟩ := tgPre_ok hξ hL hD h0 h1 h2 e0
  clear e0
  cases e1 : eqMs W' W with
  | false => rw [e1, Bool.cond_false] at e; exact absurd e (by simp)
  | true =>
    rw [e1, Bool.cond_true] at e; obtain rfl := eqMs_ok e1; obtain rfl := eqMs_ok e
    clear e1 e
    induction r generalizing gR with
    | nil => cases hT; exact ⟨[], .nil, rfl⟩
    | @cons a s tT S u _ ih =>
      cases hT with
      | cons v vs =>
        obtain ⟨f, k1, k2⟩ := ih vs
        obtain ⟨p, e, m⟩ := tgR_ok hξ w x v u
        obtain rfl := eqM_ok e
        exact ⟨_, .cons m k1, by rw [List.sum_cons, k2, tgF, tgF, List.map_cons, List.sum_cons]⟩

/-- the whole finite sum in reduced form -/
noncomputable def total (l : Fin 3 → ℝ) (tR : List (ℝ × List Nv)) (gR : List (List Nv)) : ℝ :=
  let Y := fun i => ch4 (l i); let T := tY (Y 0) (Y 1) (Y 2)
  trF T (l 0) tR + trF T (l 1) tR + trF T (l 2) tR + tgF T (1 / √(dY (Y 0) (Y 1) (Y 2))) (4 * Y 0) (4 * Y 1) (4 * Y 2) gR
/-- **One block.** All premises except the two table premises are kernel computations. -/
theorem block_ok (hξ : ∀ i, |ξ i| ≤ 1) {c : Fin 3 → ℤ} {rd : ℤ} {l : Fin 3 → ℝ} (hl : ∀ i, Ne (c i) rd (ξ i) (l i)) (l0 : ∀ i, |l i| ≤ 4) {L : Bl} {iD y0 y1 y2 t0 t1 t2 : Mo} {tT gT} {S0 S1 S2 Sg : List Mo} {tR gR} (hT : TabOk tT tR) (hG : List.Forall₂ (List.Forall₂ Nd.ok) gT gR)
    (h1 : pre 5 (c 0) (c 1) (c 2) rd (fun L' iD' y' t' => bif eqMs L'.l L.l then eqMs [iD', y'.1, y'.2.1, y'.2.2, t'.1, t'.2.1, t'.2.2] [iD, y0, y1, y2, t0, t1, t2] else false) = true)
    (a0 : TrC 0 (c 0) rd L y0 t0 tT S0) (a1 : TrC 1 (c 1) rd L y1 t1 tT S1) (a2 : TrC 2 (c 2) rd L y2 t2 tT S2) (ag : TgC L iD y0 y1 y2 gT Sg) {m : ℤ} {t : List ℤ}
    (hf : fin m t (addAll S0 (addAll S1 (addAll S2 (addAll Sg zM)))) = true) : total l tR gR ≤ (qv ξ t - m) / 2 ^ 40 := by
  obtain ⟨L', iD', y', t', e, hL, hD, ⟨Y0, Y1, Y2⟩, ⟨T0, T1, T2⟩, -⟩ := pre_ok hξ (hl 0) (hl 1) (hl 2) h1
  cases e1 : eqMs L'.l L.l with
  | false => rw [e1, Bool.cond_false] at e; exact absurd e (by simp)
  | true =>
    rw [e1, Bool.cond_true] at e; obtain rfl := Bl.inj (eqMs_ok e1); have e := eqMs_ok e
    simp only [List.cons.injEq, and_true] at e; obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := e
    obtain ⟨f0, b0, d0⟩ := a0.ok hξ hL Y0 T0 (hl 0) (l0 0) hT
    obtain ⟨f1, b1, d1⟩ := a1.ok hξ hL Y1 T1 (hl 1) (l0 1) hT
    obtain ⟨f2, b2, d2⟩ := a2.ok hξ hL Y2 T2 (hl 2) (l0 2) hT
    obtain ⟨fg, bg, dg⟩ := ag.ok hξ hL hD Y0 Y1 Y2 hG
    have z : M ξ 3 zM 0 := zM_ok _
    have := fin_ok hξ (addAll_ok b0 (addAll_ok b1 (addAll_ok b2 (addAll_ok bg z)))) hf
    rw [d0, d1, d2, dg] at this
    refine le_trans (le_of_eq ?_) this
    simp only [total]; ring

end Bolza.PaperSkeleton.IntegratedChart.LengthTaylor
#print axioms Bolza.PaperSkeleton.IntegratedChart.LengthTaylor.block_ok
#print axioms Bolza.PaperSkeleton.IntegratedChart.LengthTaylor.trRow_ok
#print axioms Bolza.PaperSkeleton.IntegratedChart.LengthTaylor.hyp_ok
