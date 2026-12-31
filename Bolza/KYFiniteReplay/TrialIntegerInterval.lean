/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.S33PsiFastEvaluatorMaterialize
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The integer interval operations used in the trial leaf evaluator.
The midpoint, radius and continuation reductions follow that evaluator. -/

set_option autoImplicit false

namespace Bolza.KYFiniteReplay.TrialIntegerInterval

open S33PsiFastEvaluatorMaterialize (withInt withInt_eq)

private theorem cast_natAbs (n : ℤ) : ((n.natAbs : ℕ) : ℝ) = |(n : ℝ)| := by
  rw [Nat.cast_natAbs, Int.cast_abs]

private theorem div_rounding_error (a : ℤ) {d : ℕ} (h : 0 < d) :
    |(a : ℝ) / d - ((a / (d : ℤ) : ℤ) : ℝ)| ≤ 1 := by
  have hPos : (0 : ℝ) < d := by exact_mod_cast h
  have hLower : (a / (d : ℤ)) * d ≤ a := Int.ediv_mul_le _ (by exact_mod_cast h.ne')
  have hUpper : a < (a / (d : ℤ) + 1) * d :=
    Int.lt_ediv_add_one_mul_self _ (by exact_mod_cast h)
  have hLowerR : ((a / (d : ℤ) : ℤ) : ℝ) * d ≤ a := by exact_mod_cast hLower
  have hUpperR : (a : ℝ) < ((a / (d : ℤ) : ℤ) + 1) * d := by exact_mod_cast hUpper
  have hl := (le_div_iff₀ hPos).2 hLowerR
  have hu := (div_lt_iff₀ hPos).2 hUpperR
  rw [abs_le]
  exact ⟨by linarith only [hl], by linarith only [hu]⟩

private theorem div_radius_upper (a d : ℕ) (h : 0 < d) : (a : ℝ) / d ≤ (a / d : ℕ) + 1 := by
  rw [div_le_iff₀ (by exact_mod_cast h), add_mul, one_mul]
  exact_mod_cast (Nat.lt_div_mul_add (a := a) h).le

abbrev Interval := ℤ × ℕ

/-- Containment in integer units. The caller supplies the scale separately. -/
def Interval.Contains (a : Interval) (x : ℝ) : Prop :=
  |x - (a.1 : ℝ)| ≤ (a.2 : ℝ)

def add (a b : Interval) : Interval := (a.1 + b.1, a.2 + b.2)

def scale (z : ℤ) (a : Interval) : Interval :=
  (z * a.1, z.natAbs * a.2)

def mul (a b : Interval) : Interval :=
  (a.1 * b.1, a.1.natAbs * b.2 + a.2 * (b.1.natAbs + b.2))

def roundShift (a : Interval) (shift : ℕ) : Interval :=
  (Int.shiftRight a.1 shift, Nat.shiftRight a.2 shift + 2)

def upper (a : Interval) : ℤ := a.1 + a.2

theorem contains_add {a b : Interval} {x y : ℝ}
    (hx : a.Contains x) (hy : b.Contains y) : (add a b).Contains (x + y) := by
  change |x - (a.1 : ℝ)| ≤ (a.2 : ℝ) at hx
  change |y - (b.1 : ℝ)| ≤ (b.2 : ℝ) at hy
  simp only [Interval.Contains, add, Int.cast_add, Nat.cast_add]
  rw [show x + y - ((a.1 : ℝ) + b.1) = (x - a.1) + (y - b.1) by ring]
  exact (abs_add_le _ _).trans (add_le_add hx hy)

theorem contains_scale {a : Interval} {x : ℝ} (z : ℤ)
    (hx : a.Contains x) : (scale z a).Contains ((z : ℝ) * x) := by
  simp only [Interval.Contains, scale, Int.cast_mul, Nat.cast_mul, cast_natAbs] at hx ⊢
  rw [← mul_sub, abs_mul]
  exact mul_le_mul_of_nonneg_left hx (abs_nonneg _)

theorem contains_mul {a b : Interval} {x y : ℝ}
    (hx : a.Contains x) (hy : b.Contains y) : (mul a b).Contains (x * y) := by
  simp only [Interval.Contains, mul, Int.cast_mul, Nat.cast_add, Nat.cast_mul, cast_natAbs] at hx hy ⊢
  let A : ℝ := a.1
  let B : ℝ := b.1
  have hy' : |y| ≤ |B| + (b.2 : ℝ) := by
    calc
      |y| = |(y - B) + B| := by rw [sub_add_cancel]
      _ ≤ |y - B| + |B| := abs_add_le _ _
      _ ≤ |B| + (b.2 : ℝ) := by linarith
  change |x * y - A * B| ≤ |A| * (b.2 : ℝ) + (a.2 : ℝ) * (|B| + b.2)
  rw [show x * y - A * B = A * (y - B) + (x - A) * y by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left hy (abs_nonneg _))
    (mul_le_mul hx hy' (abs_nonneg _) (Nat.cast_nonneg _))

theorem contains_roundShift {a : Interval} {x : ℝ} (shift : ℕ)
    (hx : a.Contains x) : (roundShift a shift).Contains (x / 2 ^ shift) := by
  have hPos : 0 < (2 : ℕ) ^ shift := by positivity
  have hCenter := div_rounding_error a.1 hPos
  have hRadius := div_radius_upper a.2 (2 ^ shift) hPos
  simp only [Nat.cast_pow, Nat.cast_ofNat] at hCenter hRadius
  change |x - (a.1 : ℝ)| ≤ (a.2 : ℝ) at hx
  change |x / 2 ^ shift - ((Int.shiftRight a.1 shift) : ℝ)| ≤
    ((Nat.shiftRight a.2 shift + 2 : ℕ) : ℝ)
  rw [show Int.shiftRight a.1 shift = a.1 / 2 ^ shift by
    simpa only [Int.shiftRight_eq, Nat.cast_pow, Nat.cast_ofNat] using
      Int.shiftRight_eq_div_pow a.1 shift,
    show Nat.shiftRight a.2 shift = a.2 / 2 ^ shift from Nat.shiftRight_eq_div_pow _ _]
  simp only [Nat.cast_add, Nat.cast_ofNat]
  rw [show x / 2 ^ shift - ((a.1 / (2 ^ shift : ℤ) : ℤ) : ℝ) =
    (x - a.1) / 2 ^ shift + ((a.1 : ℝ) / 2 ^ shift - ((a.1 / (2 ^ shift : ℤ) : ℤ) : ℝ))
    by rw [sub_div] <;> ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ shift)]
  have h := div_le_div_of_nonneg_right hx (by positivity : (0 : ℝ) ≤ 2 ^ shift)
  linarith

example : (roundShift (-11, 3) 2).Contains ((-14 : ℝ) / 2 ^ (2 : ℕ)) :=
  contains_roundShift (a := (-11, 3)) (x := -14) 2 (by norm_num [Interval.Contains])

theorem le_upper {a : Interval} {x : ℝ} (hx : a.Contains x) : x ≤ (upper a : ℝ) := by
  have h := (abs_le.mp hx).2
  simp only [upper, Int.cast_add, Int.cast_natCast]
  linarith

/-- An integer upper bound for a dot product, in the product of the input units.
Force each accumulator to a literal as in the timed evaluator. -/
def dot : List Interval → List Interval → ℤ → (ℤ → Bool) → Bool
  | m :: ms, y :: ys, a, k => withInt (a + upper (mul m y)) fun a => dot ms ys a k
  | _, _, a, k => k a

def dotUpper (ms ys : List Interval) : ℤ :=
  ((ms.zip ys).map fun p => upper (mul p.1 p.2)).sum

theorem dot_eq (ms ys : List Interval) (a : ℤ) (k : ℤ → Bool) :
    dot ms ys a k = k (a + dotUpper ms ys) := by
  induction ms generalizing ys a with
  | nil => simp [dot, dotUpper]
  | cons m ms ih =>
    cases ys with
    | nil => simp [dot, dotUpper]
    | cons y ys =>
      simp only [dot, withInt_eq, ih, dotUpper, List.zip_cons_cons, List.map_cons, List.sum_cons,
        add_assoc]

theorem dot_le_upper {ms ys : List Interval} {xs ws : List ℝ}
    (hx : List.Forall₂ Interval.Contains ms xs) (hy : List.Forall₂ Interval.Contains ys ws) :
    (((xs.zip ws).map fun p => p.1 * p.2).sum : ℝ) ≤ (dotUpper ms ys : ℝ) := by
  induction hx generalizing ys ws with
  | nil => simp [dotUpper]
  | @cons m x ms xs h hx ih =>
    cases hy with
    | nil => simp [dotUpper]
    | @cons y w ys ws hw hy =>
      simpa only [dotUpper, List.zip_cons_cons, List.map_cons, List.sum_cons, Int.cast_add]
        using add_le_add (le_upper (contains_mul h hw)) (ih hy)

end Bolza.KYFiniteReplay.TrialIntegerInterval

#print axioms Bolza.KYFiniteReplay.TrialIntegerInterval.contains_add
#print axioms Bolza.KYFiniteReplay.TrialIntegerInterval.contains_scale
#print axioms Bolza.KYFiniteReplay.TrialIntegerInterval.contains_mul
#print axioms Bolza.KYFiniteReplay.TrialIntegerInterval.contains_roundShift
#print axioms Bolza.KYFiniteReplay.TrialIntegerInterval.dot_eq
#print axioms Bolza.KYFiniteReplay.TrialIntegerInterval.dot_le_upper
