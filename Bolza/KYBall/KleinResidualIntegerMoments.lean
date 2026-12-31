/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.KleinResidualCertificate

/-! Bilinear accumulation for wedge moments with a common denominator. -/

namespace Bolza.KYBall.KleinResidualIntegerMoments

set_option autoImplicit false

open KleinResidualPolynomialTable (Term residualScale)
open KleinResidualCertificate (productMoment)

abbrev IntPair := ℤ × ℤ

def add (p q : IntPair) : IntPair := (p.1 + q.1, p.2 + q.2)

def scale (c : ℤ) (p : IntPair) : IntPair := (c * p.1, c * p.2)

def mul (p q : IntPair) : IntPair := (p.1 * q.1 + 2 * p.2 * q.2, p.1 * q.2 + p.2 * q.1)

noncomputable def eval (p : IntPair) : ℝ := (p.1 : ℝ) + (p.2 : ℝ) * Real.sqrt 2

theorem eval_add (p q : IntPair) : eval (add p q) = eval p + eval q := by
  unfold eval add
  push_cast
  ring

theorem eval_scale (c : ℤ) (p : IntPair) : eval (scale c p) = (c : ℝ) * eval p := by
  unfold eval scale
  push_cast
  ring

theorem eval_mul (p q : IntPair) : eval (mul p q) = eval p * eval q := by
  unfold eval mul
  push_cast
  have h : (Real.sqrt 2) ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
  linear_combination -((p.2 : ℝ) * (q.2 : ℝ)) * h

def sum (ps : List IntPair) : IntPair := ps.foldr add (0, 0)

private theorem eval_sum (ps : List IntPair) : eval (sum ps) = (ps.map eval).sum := by
  induction ps with
  | nil => simp [sum, eval]
  | cons p ps ih => simpa only [sum, List.foldr_cons, List.map_cons, List.sum_cons, eval_add]
      using congrArg (fun x => eval p + x) ih

def entry (get : ℕ → ℕ → IntPair) (t u : Term) : IntPair :=
  scale (t.2.2 * u.2.2) (get (t.1 + u.1) (t.2.1 + u.2.1))

/-- Each row is accumulated separately, so conversion depth is bounded by
the lengths of the two input lists. -/
def bilinear (get : ℕ → ℕ → IntPair) (P R : List Term) : IntPair :=
  sum (P.map fun t => sum (R.map (entry get t)))

private theorem sum_map_scale {α : Type*} (P : List α) (f : α → ℝ) (c : ℝ) :
    (P.map fun t => c * f t).sum = c * (P.map f).sum := by
  induction P with
  | nil => simp
  | cons t P ih => simp only [List.map_cons, List.sum_cons, ih, mul_add]

/-- Connect a scaled integer lookup to the exact wedge moment. Only indices
that occur in the two supplied coefficient lists are needed. -/
theorem eval_bilinear (get : ℕ → ℕ → IntPair) (D : ℤ) (P R : List Term)
    (h : ∀ t ∈ P, ∀ u ∈ R, eval (get (t.1 + u.1) (t.2.1 + u.2.1)) =
      (D : ℝ) * KleinResidualQuadraticMoments.eval
        (KleinResidualQuadraticMoments.M (t.1 + u.1) (t.2.1 + u.2.1))) :
    eval (bilinear get P R) =
      (D : ℝ) * KleinResidualQuadraticMoments.eval (productMoment P R) := by
  rw [bilinear, eval_sum, List.map_map, KleinResidualCertificate.eval_productMoment_bilinear,
    ← sum_map_scale]
  congr 1
  apply List.map_congr_left
  intro t ht
  change eval (sum (R.map (entry get t))) = _
  rw [eval_sum, List.map_map, ← sum_map_scale]
  congr 1
  apply List.map_congr_left
  intro u hu
  change eval (entry get t u) = _
  rw [entry, eval_scale, h t ht u hu]
  ring

end Bolza.KYBall.KleinResidualIntegerMoments

#print axioms Bolza.KYBall.KleinResidualIntegerMoments.eval_bilinear
#print axioms Bolza.KYBall.KleinResidualIntegerMoments.eval_mul
