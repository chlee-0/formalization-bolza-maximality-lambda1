/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Finite bounds for the cone patterns in the proof of the Bolza ball theorem.
Lemma B.5 supplies the signed patterns. The bounds below apply directly to
those patterns with real parameters. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open scoped BigOperators

namespace Bolza.ConePatternBounds

def sqNorm (v : Fin 3 → ℝ) : ℝ := ∑ i, v i ^ 2

def dot (u v : Fin 3 → ℝ) : ℝ := ∑ i, u i * v i

def quadraticMatrix (a b c : ℝ) (v : Fin 3 → ℝ) (i j : Fin 3) : ℝ :=
  if i = j then a * sqNorm v + (b - a) * v i ^ 2 else c * v i * v j

def quadraticEval (A : Fin 3 → Fin 3 → ℝ) (e : Fin 3 → ℝ) : ℝ :=
  ∑ i, ∑ j, e i * A i j * e j

private theorem quadratic_expand (a b c : ℝ) (v e : Fin 3 → ℝ) :
    let p : Fin 3 → ℝ := fun i => v i * e i
    quadraticEval (quadraticMatrix a b c v) e =
      a * sqNorm v * sqNorm e + (b - a) * sqNorm p +
        2 * c * (p 0 * p 1 + p 0 * p 2 + p 1 * p 2) := by
  simp [quadraticEval, quadraticMatrix, sqNorm, Fin.sum_univ_three]
  ring

private theorem pair_bound (c p q : ℝ) :
    2 * c * (p * q) ≤ |c| * (p ^ 2 + q ^ 2) := by
  have hpair : 2 * |p * q| ≤ p ^ 2 + q ^ 2 := by
    rw [abs_mul, ← sq_abs p, ← sq_abs q]
    nlinarith only [sq_nonneg (|p| - |q|)]
  calc
    2 * c * (p * q) ≤ |2 * c * (p * q)| := le_abs_self _
    _ = |c| * (2 * |p * q|) := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      ring
    _ ≤ |c| * (p ^ 2 + q ^ 2) := mul_le_mul_of_nonneg_left hpair (abs_nonneg c)

/-- Bound the quadratic form by applying the pair bound to the three off-diagonal pairs. -/
theorem quadratic_pattern (a b c : ℝ) (v e : Fin 3 → ℝ) (h : 0 ≤ a - b - 2 * |c|) :
    quadraticEval (quadraticMatrix a b c v) e ≤ a * sqNorm v * sqNorm e := by
  let p : Fin 3 → ℝ := fun i => v i * e i
  rw [quadratic_expand]
  change a * sqNorm v * sqNorm e + (b - a) * sqNorm p +
    2 * c * (p 0 * p 1 + p 0 * p 2 + p 1 * p 2) ≤ _
  have hdiag : 0 ≤ (a - b - 2 * |c|) * sqNorm p :=
    mul_nonneg h (Finset.sum_nonneg fun i _ => sq_nonneg (p i))
  simp only [sqNorm, Fin.sum_univ_three] at hdiag ⊢
  nlinarith only [hdiag, pair_bound c (p 0) (p 1), pair_bound c (p 0) (p 2),
    pair_bound c (p 1) (p 2)]

/-- Unit vectors supported on distinct coordinate axes attain the bound. -/
theorem quadratic_attained (a b c : ℝ) (v e : Fin 3 → ℝ) {i j : Fin 3} (hij : i ≠ j)
    (hv : sqNorm v = 1) (he : sqNorm e = 1)
    (hv_axis : ∀ k, k ≠ i → v k = 0) (he_axis : ∀ k, k ≠ j → e k = 0) :
    quadraticEval (quadraticMatrix a b c v) e = a := by
  have hp (k : Fin 3) : v k * e k = 0 := by
    by_cases hk : k = i
    · subst k
      rw [he_axis i hij, mul_zero]
    · rw [hv_axis k hk, zero_mul]
  rw [quadratic_expand, hv, he]
  simp [sqNorm, hp]

/-- The signed coordinate order used for both quadratic matrices in the manuscript. -/
def signedCycle (v : Fin 3 → ℝ) : Fin 3 → ℝ := ![-v 2, v 0, v 1]

theorem sqNorm_signedCycle (v : Fin 3 → ℝ) : sqNorm (signedCycle v) = sqNorm v := by
  simp [sqNorm, signedCycle, Fin.sum_univ_three]
  ring

theorem quadratic_full (a b c : ℝ) (x y e : Fin 3 → ℝ) (h : 0 ≤ a - b - 2 * |c|) :
    quadraticEval (quadraticMatrix a b c (signedCycle x) +
      quadraticMatrix a b c (signedCycle y)) e ≤ a * (sqNorm x + sqNorm y) * sqNorm e := by
  have hx := quadratic_pattern a b c (signedCycle x) e h
  have hy := quadratic_pattern a b c (signedCycle y) e h
  rw [sqNorm_signedCycle] at hx hy
  calc
    _ = quadraticEval (quadraticMatrix a b c (signedCycle x)) e +
        quadraticEval (quadraticMatrix a b c (signedCycle y)) e := by
      simp only [quadraticEval, Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib]
    _ ≤ a * sqNorm x * sqNorm e + a * sqNorm y * sqNorm e := add_le_add hx hy
    _ = _ := by ring

def cross (x y : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![x 1 * y 2 - x 2 * y 1, x 2 * y 0 - x 0 * y 2, x 0 * y 1 - x 1 * y 0]

def meanVector (h : ℝ) (x y : Fin 3 → ℝ) : Fin 3 → ℝ :=
  let u := cross x y
  ![h * u 2, -(h * u 0), -(h * u 1)]

private theorem cross_norm (x y : Fin 3 → ℝ) :
    sqNorm (cross x y) + dot x y ^ 2 = sqNorm x * sqNorm y := by
  simp [sqNorm, cross, dot, Fin.sum_univ_three]
  ring

theorem meanVector_sqNorm (h : ℝ) (x y : Fin 3 → ℝ) :
    sqNorm (meanVector h x y) = h ^ 2 * sqNorm (cross x y) := by
  simp [sqNorm, meanVector, Fin.sum_univ_three]
  ring

/-- The Euclidean norm of the mean pattern has the same cap as its paired values. -/
theorem meanVector_norm_bound (h : ℝ) (x y : Fin 3 → ℝ) :
    √(sqNorm (meanVector h x y)) ≤ |h| * (sqNorm x + sqNorm y) / 2 := by
  have hx : 0 ≤ sqNorm x := Finset.sum_nonneg fun i _ => sq_nonneg (x i)
  have hy : 0 ≤ sqNorm y := Finset.sum_nonneg fun i _ => sq_nonneg (y i)
  have hm : 0 ≤ sqNorm (meanVector h x y) := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hcross : sqNorm (cross x y) ≤ ((sqNorm x + sqNorm y) / 2) ^ 2 := by
    nlinarith only [cross_norm x y, sq_nonneg (dot x y), sq_nonneg (sqNorm x - sqNorm y)]
  apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
  rw [Real.sq_sqrt hm, meanVector_sqNorm]
  calc
    _ ≤ h ^ 2 * ((sqNorm x + sqNorm y) / 2) ^ 2 :=
      mul_le_mul_of_nonneg_left hcross (sq_nonneg _)
    _ = _ := by
      rw [show |h| * (sqNorm x + sqNorm y) / 2 =
        |h| * ((sqNorm x + sqNorm y) / 2) by ring, mul_pow, sq_abs]

/-- The trial mean bound follows from Cauchy–Schwarz and the cross product identity. -/
theorem mean_pattern (h : ℝ) (x y e : Fin 3 → ℝ) :
    |dot (meanVector h x y) e| ≤ |h| * √(sqNorm x) * √(sqNorm y) * √(sqNorm e) ∧
      |h| * √(sqNorm x) * √(sqNorm y) ≤ |h| * (sqNorm x + sqNorm y) / 2 := by
  have hx : 0 ≤ sqNorm x := Finset.sum_nonneg fun i _ => sq_nonneg (x i)
  have hy : 0 ≤ sqNorm y := Finset.sum_nonneg fun i _ => sq_nonneg (y i)
  have he : 0 ≤ sqNorm e := Finset.sum_nonneg fun i _ => sq_nonneg (e i)
  have hcross : sqNorm (cross x y) ≤ sqNorm x * sqNorm y := by
    linarith only [cross_norm x y, sq_nonneg (dot x y)]
  constructor
  · apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
    rw [sq_abs, mul_pow, mul_pow, mul_pow, Real.sq_sqrt hx, Real.sq_sqrt hy, Real.sq_sqrt he]
    calc
      dot (meanVector h x y) e ^ 2 ≤ sqNorm (meanVector h x y) * sqNorm e :=
        Finset.sum_mul_sq_le_sq_mul_sq _ _ _
      _ = h ^ 2 * sqNorm (cross x y) * sqNorm e := by rw [meanVector_sqNorm]
      _ ≤ |h| ^ 2 * sqNorm x * sqNorm y * sqNorm e := by
        rw [sq_abs]
        simpa only [mul_assoc] using
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcross (sq_nonneg h)) he
  · have hprod : √(sqNorm x) * √(sqNorm y) ≤ (sqNorm x + sqNorm y) / 2 := by
      nlinarith only [sq_nonneg (√(sqNorm x) - √(sqNorm y)), Real.sq_sqrt hx, Real.sq_sqrt hy]
    calc
      |h| * √(sqNorm x) * √(sqNorm y) = |h| * (√(sqNorm x) * √(sqNorm y)) := by ring
      _ ≤ |h| * ((sqNorm x + sqNorm y) / 2) := mul_le_mul_of_nonneg_left hprod (abs_nonneg h)
      _ = _ := by ring

/-- A rational tangent bound for the cubic gives the claimed constant on `[0, 1]`. -/
theorem cubic_slope (s : ℝ) (hs : 0 ≤ s) (_hs1 : s ≤ 1) :
    (702 / 1000) * s - (471 / 1000) * s ^ 3 ≤ 331 / 1000 := by
  -- This product is the difference between s³ and its tangent at 141/200.
  have htangent : 0 ≤ (s - 141 / 200) ^ 2 * (s + 141 / 100) :=
    mul_nonneg (sq_nonneg _) (by linarith)
  nlinarith only [htangent, hs]

run_cmd do
  for n in [``sqNorm, ``dot, ``quadraticMatrix, ``quadraticEval, ``quadratic_expand, ``pair_bound,
      ``quadratic_pattern, ``quadratic_attained, ``signedCycle, ``sqNorm_signedCycle,
      ``quadratic_full, ``cross, ``meanVector, ``cross_norm, ``meanVector_sqNorm,
      ``meanVector_norm_bound, ``mean_pattern, ``cubic_slope] do
    let info ← Lean.getConstInfo n
    if info.type.hasSorry then Lean.throwError m!"{n}: recovery in type"
    if let some value := info.value? then
      if value.hasSorry then Lean.throwError m!"{n}: recovery in value"

#print axioms sqNorm
#print axioms dot
#print axioms quadraticMatrix
#print axioms quadraticEval
#print axioms quadratic_expand
#print axioms pair_bound
#print axioms quadratic_pattern
#print axioms quadratic_attained
#print axioms signedCycle
#print axioms sqNorm_signedCycle
#print axioms quadratic_full
#print axioms cross
#print axioms meanVector
#print axioms cross_norm
#print axioms meanVector_sqNorm
#print axioms meanVector_norm_bound
#print axioms mean_pattern
#print axioms cubic_slope

end Bolza.ConePatternBounds
