/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYFiniteReplay.Analytic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

noncomputable section
set_option autoImplicit false

namespace Bolza.KYFiniteReplay.LengthPolarization

open Analytic (eval monomial)
open PaperSkeleton.Theta (Triple)
open Finset
open scoped BigOperators

private def homogeneous {K : Type*} [Field K] (x : Fin 3 → K) (d : Fin 4) : K :=
  match d.val with
  | 0 => 1
  | 1 => x 0
  | 2 => x 1
  | _ => x 2

/-- The indices of the two homogeneous factors, in the analytic table's
order of its ten monomials. Index zero denotes the constant coordinate. -/
private def factors (k : Fin 10) : Fin 4 × Fin 4 :=
  match k.val with
  | 0 => (0, 0)
  | 1 => (0, 1)
  | 2 => (0, 2)
  | 3 => (0, 3)
  | 4 => (1, 1)
  | 5 => (1, 2)
  | 6 => (1, 3)
  | 7 => (2, 2)
  | 8 => (2, 3)
  | _ => (3, 3)

private theorem monomial_factors (x : Triple) (k : Fin 10) :
    monomial x k = homogeneous x (factors k).1 * homogeneous x (factors k).2 := by
  fin_cases k <;> simp [monomial, homogeneous, factors]

def polarMonomial {K : Type*} [Field K] (x y : Fin 3 → K) (k : Fin 10) : K :=
  (homogeneous x (factors k).1 * homogeneous y (factors k).2 +
    homogeneous y (factors k).1 * homogeneous x (factors k).2) / 2

private theorem homogeneous_cast (x : Fin 3 → ℚ) (d : Fin 4) :
    ((homogeneous x d : ℚ) : ℝ) = homogeneous (fun i => (x i : ℝ)) d := by
  fin_cases d <;> simp [homogeneous]

/-- Rational and real polarization use the same monomial order and factors. -/
theorem polarMonomial_cast (x y : Fin 3 → ℚ) (k : Fin 10) :
    ((polarMonomial x y k : ℚ) : ℝ) =
      polarMonomial (fun i => (x i : ℝ)) (fun i => (y i : ℝ)) k := by
  simp only [polarMonomial, Rat.cast_div, Rat.cast_add, Rat.cast_mul, Rat.cast_ofNat,
    homogeneous_cast]

/-- The symmetric polarization of a row of the length table. -/
def polarEval (a : Fin 10 → ℝ) (x y : Triple) : ℝ :=
  ∑ k, a k * polarMonomial x y k

theorem polarEval_comm (a : Fin 10 → ℝ) (x y : Triple) : polarEval a x y = polarEval a y x := by
  unfold polarEval polarMonomial
  exact sum_congr rfl fun k _ => by rw [add_comm]

variable {ι : Type*} [Fintype ι]

private def center (v : ι → Triple) (w : ι → ℝ) : Triple := fun i => ∑ j, w j * v j i

private theorem homogeneous_center (v : ι → Triple) (w : ι → ℝ) (hw : ∑ j, w j = 1)
    (d : Fin 4) : homogeneous (center v w) d = ∑ j, w j * homogeneous (v j) d := by
  fin_cases d
  · simpa [homogeneous] using hw.symm
  · simp [homogeneous, center]
  · simp [homogeneous, center]
  · simp [homogeneous, center]

private theorem weighted_product (w f g : ι → ℝ) :
    (∑ i, w i * f i) * (∑ j, w j * g j) = ∑ i, ∑ j, w i * w j * (f i * g j) := by
  rw [Finset.sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  exact sum_congr rfl fun j _ => by ring

private theorem monomial_center (v : ι → Triple) (w : ι → ℝ) (hw : ∑ j, w j = 1)
    (k : Fin 10) :
    monomial (center v w) k = ∑ i, ∑ j, w i * w j * polarMonomial (v i) (v j) k := by
  let f (i : ι) := homogeneous (v i) (factors k).1
  let g (i : ι) := homogeneous (v i) (factors k).2
  rw [monomial_factors, homogeneous_center v w hw, homogeneous_center v w hw]
  change (∑ i, w i * f i) * (∑ j, w j * g j) = _
  calc
    _ = ((∑ i, w i * f i) * (∑ j, w j * g j) +
          (∑ i, w i * g i) * (∑ j, w j * f j)) / 2 := by ring
    _ = _ := by
      rw [weighted_product, weighted_product, ← Finset.sum_add_distrib, Finset.sum_div]
      refine sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib, Finset.sum_div]
      refine sum_congr rfl fun j _ => ?_
      change (w i * w j * (f i * g j) + w i * w j * (g i * f j)) / 2 =
        w i * w j * ((f i * g j + f j * g i) / 2)
      ring

/-- At a convex combination of vertices, each quadratic row is the
weighted average of its symmetric vertex-pair values. -/
theorem eval_center (a : Fin 10 → ℝ) (v : ι → Triple) (w : ι → ℝ)
    (hw : ∑ j, w j = 1) :
    eval a (fun i => ∑ j, w j * v j i) = ∑ i, ∑ j, w i * w j * polarEval a (v i) (v j) := by
  change eval a (center v w) = _
  unfold eval polarEval
  calc
    _ = ∑ k, ∑ i, ∑ j, a k * (w i * w j * polarMonomial (v i) (v j) k) := by
      simp only [monomial_center v w hw, Finset.mul_sum]
    _ = ∑ i, ∑ k, ∑ j, a k * (w i * w j * polarMonomial (v i) (v j) k) := Finset.sum_comm
    _ = ∑ i, ∑ j, ∑ k, a k * (w i * w j * polarMonomial (v i) (v j) k) :=
      sum_congr rfl fun i _ => Finset.sum_comm
    _ = _ := by
      simp only [Finset.mul_sum]
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
      ring

/-- A bound at all vertex pairs controls the evaluated row throughout
their convex hull. The replay still supplies the ordered vertices and
their coefficient enclosures for the current box. -/
theorem eval_le_of_polar_bounds (a : Fin 10 → ℝ) (v : ι → Triple) (w : ι → ℝ)
    (hw₀ : ∀ i, 0 ≤ w i) (hw : ∑ j, w j = 1) {U : ℝ}
    (h : ∀ i j, polarEval a (v i) (v j) ≤ U) :
    eval a (fun i => ∑ j, w j * v j i) ≤ U := by
  rw [eval_center a v w hw]
  calc
    _ ≤ ∑ i, ∑ j, w i * w j * U :=
      sum_le_sum fun i _ => sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left (h i j) (mul_nonneg (hw₀ i) (hw₀ j))
    _ = U := by
      simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul, hw, one_mul]

end Bolza.KYFiniteReplay.LengthPolarization

#print axioms Bolza.KYFiniteReplay.LengthPolarization.polarEval_comm
#print axioms Bolza.KYFiniteReplay.LengthPolarization.eval_center
#print axioms Bolza.KYFiniteReplay.LengthPolarization.eval_le_of_polar_bounds
#print axioms Bolza.KYFiniteReplay.LengthPolarization.polarMonomial_cast
