/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.IntegratedChart.LengthTaylor.Block

/-! Integer balls of scale `2^80` for the tables of the block check: sum, product, inverse, inverse root, `exp`, `th`.
Functions in continuation form; a failed check gives `false`. -/
set_option autoImplicit false
set_option maxRecDepth 4096

namespace Bolza.PaperSkeleton.IntegratedChart.LengthTaylor

/-- `2^80` -/
def S80 : Int := 1208925819614629174706176
def N80 : Nat := 1208925819614629174706176
structure Ba where
  n : Int
  e : Nat
/-- the real number `x` is in the ball -/
def Ba.In (b : Ba) (x : ℝ) : Prop := |2 ^ 80 * x - (b.n : ℝ)| ≤ (b.e : ℝ)
def Ba.add (a b : Ba) : Ba := ⟨a.n + b.n, a.e + b.e⟩
def Ba.sub (a b : Ba) : Ba := ⟨a.n - b.n, a.e + b.e⟩
def Ba.sc (k : Int) (a : Ba) : Ba := ⟨k * a.n, k.natAbs * a.e⟩
def Ba.i (z : Int) : Ba := ⟨z * S80, 0⟩
def Ba.mul (a b : Ba) : Ba := ⟨a.n * b.n / S80, (a.n.natAbs * b.e + b.n.natAbs * a.e + a.e * b.e) / N80 + 2⟩
def Ba.dv (a : Ba) (k : Nat) : Ba := ⟨a.n / (k : Int), a.e / k + 2⟩
def fB (b : Ba) (c : Ba → Bool) : Bool := fZ b.n fun n => fN b.e fun e => c ⟨n, e⟩
def Ba.inv (a : Ba) (c : Ba → Bool) : Bool := match a.n with
  | .ofNat n => bif Nat.blt a.e n then fB ⟨Int.ofNat (N80 * N80 / n), N80 * N80 * a.e / (n * (n - a.e)) + 2⟩ c else false
  | .negSucc _ => false
/-- `1/√x` for `x ≥ 1/16`; the start of the check is an unproved value of Newton's method -/
def Ba.isq (a : Ba) (c : Ba → Bool) : Bool := match a.n with
  | .ofNat n => bif Nat.ble (N80 + 16 * a.e) (16 * n) then newton (N80 * N80 * N80 / n) 9 N80 fun q =>
      fB ((Ba.mul ⟨Int.ofNat q, 0⟩ ⟨Int.ofNat q, 0⟩).mul a) fun t => fB ⟨Int.ofNat q, 4 * ((t.n - S80).natAbs + t.e)⟩ c else false
  | .negSucc _ => false
/-- `Σ x^m/m!` by Horner's rule -/
def horB (x : Ba) : Nat → Ba → (Ba → Bool) → Bool
  | 0, a, c => c a
  | k + 1, a, c => fB ((Ba.i 1).add ((x.mul a).dv (k + 1))) fun a => horB x k a c
def Ba.exp (x : Ba) (c : Ba → Bool) : Bool := bif Nat.ble (x.n.natAbs + x.e) N80 then horB x 26 (Ba.i 1) fun a => fB ⟨a.n, a.e + 1⟩ c else false
def Ba.th (x : Ba) (c : Ba → Bool) : Bool := x.exp fun E => fB (E.mul E) fun F => (F.add (Ba.i 1)).inv fun G => fB ((Ba.i 1).sub (G.sc 2)) c

theorem S80_eq : (S80 : ℝ) = 2 ^ 80 := by norm_num [S80]
theorem N80_eq : (N80 : ℝ) = 2 ^ 80 := by norm_num [N80]
theorem N80_pos : 0 < N80 := by norm_num [N80]
theorem nabs (n : ℤ) : ((n.natAbs : ℕ) : ℝ) = |(n : ℝ)| := by rw [Nat.cast_natAbs, Int.cast_abs]
theorem fB_eq (b : Ba) (c : Ba → Bool) : fB b c = c b := by simp [fB]
theorem ndiv (a b : ℕ) (h : 0 < b) : (a : ℝ) / b ≤ (a / b : ℕ) + 1 := by
  rw [div_le_iff₀ (by exact_mod_cast h)]; have := (Nat.lt_div_mul_add (a := a) h).le; rw [add_mul, one_mul]; exact_mod_cast this

namespace Ba
variable {a b : Ba} {x y : ℝ}
/-- a step of a check: the ball becomes opaque and keeps its meaning -/
theorem step (h : a.In x) {c : Ba → Bool} (hc : fB a c = true) : ∃ b, b.In x ∧ c b = true := ⟨a, h, by rwa [fB_eq] at hc⟩
theorem In.cg (h : a.In x) (e : x = y) : a.In y := e ▸ h
theorem i_in (z : ℤ) : (Ba.i z).In z := by simp only [Ba.In, Ba.i]; push_cast; rw [S80_eq, mul_comm, sub_self, abs_zero]
theorem one_in : (Ba.i 1).In 1 := by simpa using i_in 1
theorem add_in (h : a.In x) (h' : b.In y) : (a.add b).In (x + y) := by
  simp only [Ba.In, Ba.add] at *; push_cast; rw [show (2 : ℝ) ^ 80 * (x + y) - (a.n + b.n) = (2 ^ 80 * x - a.n) + (2 ^ 80 * y - b.n) by ring]; exact (abs_add_le _ _).trans (add_le_add h h')
theorem sub_in (h : a.In x) (h' : b.In y) : (a.sub b).In (x - y) := by
  simp only [Ba.In, Ba.sub] at *; push_cast; rw [show (2 : ℝ) ^ 80 * (x - y) - (a.n - b.n) = (2 ^ 80 * x - a.n) - (2 ^ 80 * y - b.n) by ring]; exact (abs_sub _ _).trans (add_le_add h h')
theorem sc_in (k : ℤ) (h : a.In x) : (a.sc k).In (k * x) := by
  simp only [Ba.In, Ba.sc] at *; push_cast; rw [show (2 : ℝ) ^ 80 * (k * x) - k * a.n = k * (2 ^ 80 * x - a.n) by ring, abs_mul, nabs]; exact mul_le_mul_of_nonneg_left h (abs_nonneg _)
theorem fl80 (a : ℤ) : |(a : ℝ) / 2 ^ 80 - ((a / S80 : ℤ) : ℝ)| ≤ 1 := by
  have := fl a N80_pos; rwa [N80_eq] at this
theorem mul_in (h : a.In x) (h' : b.In y) : (a.mul b).In (x * y) := by
  have e := fl80 (a.n * b.n); have g := ndiv (a.n.natAbs * b.e + b.n.natAbs * a.e + a.e * b.e) N80 N80_pos
  simp only [Ba.In, Ba.mul] at *; push_cast at e g ⊢; rw [N80_eq, nabs, nabs] at g
  set A : ℝ := (a.n : ℝ); set C : ℝ := (b.n : ℝ); set d := 2 ^ 80 * x - A; set f := 2 ^ 80 * y - C
  have k : |A * f + C * d + d * f| ≤ |A| * b.e + |C| * a.e + a.e * b.e := by
    refine (abs_add_three _ _ _).trans ?_; rw [abs_mul, abs_mul, abs_mul]
    have := mul_le_mul h h' (abs_nonneg _) (Nat.cast_nonneg _); have := mul_le_mul_of_nonneg_left h' (abs_nonneg A); have := mul_le_mul_of_nonneg_left h (abs_nonneg C); linarith
  rw [show (2 : ℝ) ^ 80 * (x * y) - ((a.n * b.n / S80 : ℤ) : ℝ) = (A * f + C * d + d * f) / 2 ^ 80 + (A * C / 2 ^ 80 - ((a.n * b.n / S80 : ℤ) : ℝ)) by simp only [d, f]; field_simp; ring]
  refine (abs_add_le _ _).trans ?_; rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 80)]
  have := div_le_div_of_nonneg_right k (by positivity : (0 : ℝ) ≤ 2 ^ 80); linarith
theorem dv_in (h : a.In x) {k : ℕ} (hk : 0 < k) : (a.dv k).In (x / k) := by
  have e := fl a.n hk; have g := ndiv a.e k hk; have k0 : (0 : ℝ) < k := by exact_mod_cast hk
  simp only [Ba.In, Ba.dv] at *; push_cast at e g ⊢
  rw [show (2 : ℝ) ^ 80 * (x / k) - ((a.n / (k : ℤ) : ℤ) : ℝ) = (2 ^ 80 * x - a.n) / k + ((a.n : ℝ) / k - ((a.n / (k : ℤ) : ℤ) : ℝ)) by field_simp; ring]
  refine (abs_add_le _ _).trans ?_; rw [abs_div, abs_of_pos k0]; have := div_le_div_of_nonneg_right h k0.le; linarith
theorem inv_aux {P x n e : ℝ} (P0 : 0 < P) (h : |P * x - n| ≤ e) (en : e < n) (e0 : 0 ≤ e) : |P * (1 / x) - P * P / n| ≤ P * P * e / (n * (n - e)) := by
  have x0 : 0 < P * x := by linarith [(abs_le.1 h).1]
  have x1 : 0 < x := pos_of_mul_pos_right x0 P0.le
  have nr : 0 < n := by linarith
  rw [show P * (1 / x) - P * P / n = -(P * P * (P * x - n)) / (n * (P * x)) by field_simp; ring, abs_div, abs_neg, abs_mul, abs_of_pos (mul_pos nr x0), abs_of_pos (mul_pos P0 P0)]
  exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left h (by positivity)) (mul_pos nr (by linarith)) (mul_le_mul_of_nonneg_left (by linarith [(abs_le.1 h).1]) nr.le)
theorem invB_ok (h : a.In x) {c : Ba → Bool} (hc : a.inv c = true) : 0 < x ∧ ∃ b, b.In (1 / x) ∧ c b = true := by
  obtain ⟨n, e⟩ := a; rcases n with n | n
  · simp only [Ba.inv, fB_eq] at hc; cases l : Nat.blt e n with
    | false => simp [l] at hc
    | true =>
      rw [l, Bool.cond_true] at hc; have l : e < n := by simpa using l
      have en : (e : ℝ) < n := by exact_mod_cast l
      simp only [Ba.In, Int.ofNat_eq_natCast, Int.cast_natCast] at h
      have h' := abs_le.1 h; have e0 : (0 : ℝ) ≤ e := Nat.cast_nonneg _
      have x0 : 0 < 2 ^ 80 * x := by linarith
      have x1 : 0 < x := by by_contra k; have := mul_nonpos_of_nonneg_of_nonpos (by positivity : (0 : ℝ) ≤ 2 ^ 80) (not_lt.1 k); linarith
      refine ⟨x1, _, ?_, hc⟩
      have n0 : 0 < n := by omega
      have g := ndiv (N80 * N80 * e) (n * (n - e)) (Nat.mul_pos n0 (by omega))
      have f : |((N80 * N80 : ℕ) : ℝ) / n - ((N80 * N80 / n : ℕ) : ℝ)| ≤ 1 := by
        have := fl ((N80 * N80 : ℕ) : ℤ) n0; rwa [← Int.natCast_div, Int.cast_natCast, Int.cast_natCast] at this
      have q := inv_aux (by positivity : (0 : ℝ) < 2 ^ 80) h en e0
      rw [Nat.cast_mul (N80 * N80), Nat.cast_mul N80, Nat.cast_mul n, Nat.cast_sub l.le, N80_eq] at g; rw [Nat.cast_mul N80, N80_eq] at f
      simp only [Ba.In, Int.ofNat_eq_natCast]; rw [Int.cast_natCast, Nat.cast_add, Nat.cast_ofNat]
      generalize ((N80 * N80 / n : ℕ) : ℝ) = q₁ at *; generalize ((N80 * N80 * e / (n * (n - e)) : ℕ) : ℝ) = q₂ at *
      generalize (2 : ℝ) ^ 80 * (1 / x) = q₃ at *; generalize (2 : ℝ) ^ 80 * 2 ^ 80 / (n : ℝ) = q₄ at *; generalize (2 : ℝ) ^ 80 * 2 ^ 80 * (e : ℝ) / ((n : ℝ) * ((n : ℝ) - e)) = q₅ at *
      linarith [abs_sub_le q₃ q₄ q₁]
  · simp [Ba.inv] at hc
theorem newton_ok (X : ℕ) (k q : ℕ) {c : ℕ → Bool} (h : newton X k q c = true) : ∃ q, c q = true := by
  induction k generalizing q with | zero => exact ⟨_, h⟩ | succ k ih => rw [newton, fN_eq] at h; exact ih _ h
theorem isqB_ok (h : a.In x) {c : Ba → Bool} (hc : a.isq c = true) : 0 < x ∧ ∃ b, b.In (1 / √x) ∧ c b = true := by
  obtain ⟨n, e⟩ := a; rcases n with n | n
  · simp only [Ba.isq] at hc; cases l : Nat.ble (N80 + 16 * e) (16 * n) with
    | false => simp [l] at hc
    | true =>
      rw [l, Bool.cond_true] at hc; have l : N80 + 16 * e ≤ 16 * n := by simpa using l
      obtain ⟨q, hc⟩ := newton_ok _ _ _ hc
      have x1 : 1 / 16 ≤ x := by
        have l : (N80 : ℝ) + 16 * e ≤ 16 * n := by exact_mod_cast l
        have := (abs_le.1 h).1; simp only [Int.ofNat_eq_natCast, Int.cast_natCast] at this; rw [N80_eq] at l; nlinarith
      have x0 : 0 < x := by linarith
      set u : ℝ := q / 2 ^ 80 with hu
      have hq : (⟨Int.ofNat q, 0⟩ : Ba).In u := by simp only [Ba.In, Int.ofNat_eq_natCast, Int.cast_natCast, hu]; rw [mul_div_cancel₀ _ (by positivity)]; simp
      obtain ⟨t, ht, hc⟩ := step (mul_in (mul_in hq hq) h) hc
      rw [fB_eq] at hc; refine ⟨x0, _, ?_, hc⟩
      have s0 := Real.sqrt_pos.2 x0; have s1 : 1 / 4 ≤ √x := Real.le_sqrt_of_sq_le (by linarith); have sq := Real.sq_sqrt x0.le
      have u0 : 0 ≤ u := by positivity
      have k : |2 ^ 80 * (u * u * x - 1)| ≤ |(t.n : ℝ) - 2 ^ 80| + (t.e : ℝ) := by
        rw [show (2 : ℝ) ^ 80 * (u * u * x - 1) = (2 ^ 80 * (u * u * x) - (t.n : ℝ)) + ((t.n : ℝ) - 2 ^ 80) by ring]; have := abs_add_le (2 ^ 80 * (u * u * x) - (t.n : ℝ)) ((t.n : ℝ) - (2 : ℝ) ^ 80); simp only [Ba.In] at ht; linarith
      have m : |1 / √x - u| ≤ 4 * |u * u * x - 1| := by
        have v : (1 / √x - u) * (√x * (u * √x + 1)) = -(u * u * x - 1) := by field_simp; linear_combination (-u ^ 2) * sq
        have w : 1 / 4 ≤ √x * (u * √x + 1) := by nlinarith [mul_nonneg u0 s0.le, mul_nonneg (mul_nonneg u0 s0.le) s0.le]
        have := congrArg abs v; rw [abs_neg, abs_mul, abs_of_pos (by linarith : 0 < √x * (u * √x + 1))] at this
        rw [← this]; nlinarith [abs_nonneg (1 / √x - u)]
      simp only [Ba.In, Int.ofNat_eq_natCast, Int.cast_natCast]; push_cast [nabs]; rw [S80_eq, show (2 : ℝ) ^ 80 * (1 / √x) - q = 2 ^ 80 * (1 / √x - u) by rw [hu]; field_simp, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 80)]
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 80)] at k; have := mul_le_mul_of_nonneg_left m (by positivity : (0 : ℝ) ≤ 2 ^ 80); generalize (2 : ℝ) ^ 80 = P at *; linarith
  · simp [Ba.isq] at hc

theorem horB_ok (hx : a.In x) (k : ℕ) (hy : b.In y) {c : Ba → Bool} (hc : horB a k b c = true) : ∃ d, d.In (ex k x + x ^ k / k.factorial * y) ∧ c d = true := by
  induction k generalizing b y with
  | zero => exact ⟨b, by simpa [ex] using hy, hc⟩
  | succ k ih =>
    obtain ⟨b', h, hc⟩ := step (add_in one_in (dv_in (mul_in hx hy) k.succ_pos)) hc
    obtain ⟨d, h, hc⟩ := ih h hc
    refine ⟨d, h.cg ?_, hc⟩
    have := Nat.factorial_pos k; rw [ex, ex, Finset.sum_range_succ, Nat.factorial_succ]; push_cast; field_simp; ring
theorem exp_ok (hx : a.In x) {c : Ba → Bool} (hc : a.exp c = true) : ∃ d, d.In (Real.exp x) ∧ c d = true := by
  simp only [Ba.exp] at hc; cases l : Nat.ble (a.n.natAbs + a.e) N80 with
  | false => simp [l] at hc
  | true =>
    rw [l, Bool.cond_true] at hc; have l : a.n.natAbs + a.e ≤ N80 := by simpa using l
    have x1 : |x| ≤ 1 := by
      have l : ((a.n.natAbs : ℕ) : ℝ) + a.e ≤ N80 := by exact_mod_cast l
      rw [nabs, N80_eq] at l
      have := abs_add_le (2 ^ 80 * x - (a.n : ℝ)) (a.n : ℝ); simp only [Ba.In] at hx; rw [sub_add_cancel, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 80)] at this
      have : (2 : ℝ) ^ 80 * |x| ≤ 2 ^ 80 * 1 := by linarith
      exact le_of_mul_le_mul_left this (by positivity)
    obtain ⟨d, h, hc⟩ := horB_ok hx 26 one_in hc
    rw [fB_eq] at hc; refine ⟨_, ?_, hc⟩
    have e : ex 26 x + x ^ 26 / (Nat.factorial 26 : ℝ) * 1 = ex 27 x := by rw [ex, ex, Finset.sum_range_succ _ 26, mul_one]
    have r := ex_le x1 27 (by norm_num); have p : |x| ^ 27 ≤ 1 := pow_le_one₀ (abs_nonneg _) x1
    have k : (((27 + 1 : ℕ) : ℝ) / (Nat.factorial 27 * (27 : ℕ))) ≤ 1 / 2 ^ 80 := by norm_num [Nat.factorial]
    have r : |Real.exp x - ex 27 x| ≤ 1 / 2 ^ 80 := r.trans ((mul_le_mul p k (by positivity) zero_le_one).trans (by rw [one_mul]))
    rw [e] at h; simp only [Ba.In] at h ⊢; push_cast
    rw [show (2 : ℝ) ^ 80 * Real.exp x - d.n = 2 ^ 80 * (Real.exp x - ex 27 x) + (2 ^ 80 * ex 27 x - d.n) by ring]
    refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 80)]
    have := mul_le_mul_of_nonneg_left r (by positivity : (0 : ℝ) ≤ 2 ^ 80); rw [mul_one_div_cancel (by positivity)] at this; linarith
theorem th_ok (hx : a.In x) {c : Ba → Bool} (hc : a.th c = true) : ∃ d, d.In (Bolza.PaperSkeleton.IntegratedChart.LengthTaylor.th x) ∧ c d = true := by
  obtain ⟨E, hE, hc⟩ := exp_ok hx hc; obtain ⟨F, hF, hc⟩ := step (mul_in hE hE) hc
  obtain ⟨-, G, hG, hc⟩ := invB_ok (add_in hF one_in) hc; rw [fB_eq] at hc
  refine ⟨_, (sub_in one_in (sc_in 2 hG)).cg ?_, hc⟩
  have := Real.exp_pos x; rw [Bolza.PaperSkeleton.IntegratedChart.LengthTaylor.th, Real.sinh_eq, Real.cosh_eq, Real.exp_neg]; push_cast; field_simp; ring
/-- upper and lower ends -/
theorem lt_of (h : a.In x) (h' : b.In y) (l : a.n + a.e < b.n - b.e) : x < y := by
  have l : (a.n : ℝ) + a.e < b.n - b.e := by exact_mod_cast l
  have := (abs_le.1 h).2; have := (abs_le.1 h').1
  exact lt_of_mul_lt_mul_left (by linarith : (2 : ℝ) ^ 80 * x < 2 ^ 80 * y) (by positivity)
end Ba
end Bolza.PaperSkeleton.IntegratedChart.LengthTaylor
