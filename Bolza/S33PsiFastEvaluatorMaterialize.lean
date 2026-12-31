/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.S33PsiRoundedComplex
import Mathlib.Data.Fin.Tuple.Basic

/-! Force exact rational endpoints before passing a box to a continuation.
A let-bound box can still carry suspended endpoint computations. Case analysis on
the numerator and denominator lets the continuation use the evaluated integers.
The equations below erase every such evaluation step from the mathematical input. -/

@[expose] public section
set_option autoImplicit false

namespace Bolza.S33PsiFastEvaluatorMaterialize

open S33PsiIntervalArithmetic (Interval)
open S33PsiRoundedComplex (ComplexBox)

universe u v

def withNat {R : Sort u} (n : ℕ) (k : ℕ → R) : R :=
  Nat.casesOn n (k 0) (fun m => k m.succ)

theorem withNat_eq {R : Sort u} (n : ℕ) (k : ℕ → R) : withNat n k = k n := by
  cases n <;> rfl

def withInt {R : Sort u} (n : ℤ) (k : ℤ → R) : R :=
  match n with
  | .ofNat m => withNat m fun value => k (.ofNat value)
  | .negSucc m => withNat m fun value => k (.negSucc value)

theorem withInt_eq {R : Sort u} (n : ℤ) (k : ℤ → R) : withInt n k = k n := by
  cases n <;> simp only [withInt, withNat_eq]

def withRat {R : Sort u} (q : ℚ) (k : ℚ → R) : R :=
  match q with
  | ⟨num, den, _, _⟩ =>
      withInt num fun n =>
      withNat den fun d =>
      k ((n : ℚ) / (d : ℚ))

theorem withRat_eq {R : Sort u} (q : ℚ) (k : ℚ → R) : withRat q k = k q := by
  cases q
  simp only [withRat, withInt_eq, withNat_eq] <;> exact congrArg k (Rat.num_div_den _)

def withInterval {R : Sort u} (a : Interval) (k : Interval → R) : R :=
  withRat a.lo fun lo =>
  withRat a.hi fun hi =>
  k ⟨lo, hi⟩

theorem withInterval_eq {R : Sort u} (a : Interval) (k : Interval → R) :
    withInterval a k = k a := by
  cases a
  simp only [withInterval, withRat_eq]

def withBox {R : Sort u} (a : ComplexBox) (k : ComplexBox → R) : R :=
  withInterval a.re fun re =>
  withInterval a.im fun im =>
  k ⟨re, im⟩

theorem withBox_eq {R : Sort u} (a : ComplexBox) (k : ComplexBox → R) :
    withBox a k = k a := by
  cases a
  simp only [withBox, withInterval_eq]

-- Evaluate a finite family with a continuation for each component.
def forFin {A : Type v} {R : Sort u} :
    (n : ℕ) → (Fin n → (A → R) → R) → ((Fin n → A) → R) → R
  | 0, _, k => k Fin.elim0
  | n + 1, eval, k =>
      eval 0 fun head =>
      forFin n (fun i => eval i.succ) fun tail =>
      k (Fin.cons head tail)

private theorem forFin_apply {A : Type v} {R : Sort u} (n : ℕ) (f : Fin n → A)
    (k : (Fin n → A) → R) : forFin n (fun i next => next (f i)) k = k f := by
  induction n with
  | zero =>
      change k Fin.elim0 = k f
      apply congrArg k
      funext i
      exact i.elim0
  | succ n ih =>
      change (forFin n (fun i next => next (Fin.tail f i))
        (fun tail => k (Fin.cons (f 0) tail))) = k f
      rw [ih, Fin.cons_self_tail]

theorem forFin_eq {A : Type v} {R : Sort u} (n : ℕ) (eval : Fin n → (A → R) → R)
    (f : Fin n → A) (h : ∀ i next, eval i next = next (f i)) (k : (Fin n → A) → R) :
    forFin n eval k = k f := by
  rw [show eval = (fun i next => next (f i)) from funext fun i => funext (h i)]
  exact forFin_apply n f k

end Bolza.S33PsiFastEvaluatorMaterialize
