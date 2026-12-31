/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.KleinResidualPolynomialTable
import Bolza.KYBall.KleinResidualQuadraticMoments

/-! Reduce the squared wedge residual bound to a comparison of exact
rational pairs. The comparison uses the scaled literal polynomial tables. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Bolza.KYBall.KleinResidualCertificate

open MeasureTheory
open ThinPartFermi (Plane)
open KleinOctagonSquare (chi)
open KleinTrialMonomial (monomial)
open KleinResidualInvariantJets (radial angular)
open KleinResidualWedgeMoments (wedge integrableOn_wedge)
open KleinResidualPolynomialTable (Term q a b trialScale residualScale zStar)
open KleinResidualQuadraticMoments (Pair M)

local notation "poly" => KleinResidualPolynomialTable.eval
local notation "realValue" => KleinResidualQuadraticMoments.eval
local notation "pairScale" => KleinResidualQuadraticMoments.scale
local notation "pairAdd" => KleinResidualQuadraticMoments.add
local notation "pairLt" => KleinResidualQuadraticMoments.lt

private theorem chi_pos : 0 < chi := by
  unfold chi
  exact sub_pos.mpr ((Real.lt_sqrt (by norm_num)).mpr (by norm_num))

private theorem continuous_monomial (i j : ℕ) :
    Continuous (fun p : Plane => monomial i j (radial p, angular p)) := by
  have hr : Continuous radial := by unfold radial OctagonResidualTrial.radiusSq; fun_prop
  have hw : Continuous angular := by unfold angular OctagonResidualTrial.omega; fun_prop
  exact (hr.pow i).mul (hw.pow j)

private theorem continuous_table (P : List Term) :
    Continuous (fun p : Plane => poly P (radial p, angular p)) := by
  induction P with
  | nil => exact continuous_const
  | cons t P ih =>
    rcases t with ⟨i, j, c⟩
    exact (continuous_const.mul (continuous_monomial i j)).add ih

private def multiplyRow (i j : ℕ) (c : ℤ) (P : List Term) : List Term :=
  P.map fun (k, l, d) => (i + k, j + l, c * d)

private theorem eval_multiplyRow (i j : ℕ) (c : ℤ) (P : List Term) (p : Plane) :
    poly (multiplyRow i j c P) p = ((c : ℝ) * monomial i j p) * poly P p := by
  induction P with
  | nil => simp [multiplyRow, KleinResidualPolynomialTable.eval]
  | cons t P ih =>
    rcases t with ⟨k, l, d⟩
    change ((c * d : ℤ) : ℝ) * monomial (i + k) (j + l) p +
      poly (multiplyRow i j c P) p =
      ((c : ℝ) * monomial i j p) * ((d : ℝ) * monomial k l p + poly P p)
    rw [ih]
    simp only [monomial, pow_add, Int.cast_mul]
    ring

private def multiply (P R : List Term) : List Term :=
  P.flatMap fun (i, j, c) => multiplyRow i j c R

private theorem eval_multiply (P R : List Term) (p : Plane) :
    poly (multiply P R) p = poly P p * poly R p := by
  induction P with
  | nil => simp [multiply, KleinResidualPolynomialTable.eval]
  | cons t P ih =>
    rcases t with ⟨i, j, c⟩
    change poly (multiplyRow i j c R ++ multiply P R) p =
      ((c : ℝ) * monomial i j p + poly P p) * poly R p
    rw [KleinResidualPolynomialTable.eval_append, eval_multiplyRow, ih, add_mul]

/-- Pair-valued integral of one polynomial table divided by the common wedge slope. -/
def tableMoment : List Term → Pair
  | [] => ⟨0, 0⟩
  | (i, j, c) :: P => pairAdd (pairScale (c : ℚ) (M i j)) (tableMoment P)

theorem integral_table (P : List Term) :
    (∫ p in wedge chi, poly P (radial p, angular p)) = chi * realValue (tableMoment P) := by
  induction P with
  | nil => simp [KleinResidualPolynomialTable.eval, tableMoment, KleinResidualQuadraticMoments.eval]
  | cons t P ih =>
    rcases t with ⟨i, j, c⟩
    have h₁ : IntegrableOn (fun p => (c : ℝ) * (radial p ^ i * angular p ^ j)) (wedge chi) :=
      integrableOn_wedge chi_pos ((continuous_monomial i j).const_mul (c : ℝ))
    have h₂ : IntegrableOn (fun p => poly P (radial p, angular p)) (wedge chi) :=
      integrableOn_wedge chi_pos (continuous_table P)
    change (∫ p in wedge chi, (c : ℝ) * (radial p ^ i * angular p ^ j) +
        poly P (radial p, angular p)) = chi * realValue (tableMoment ((i, j, c) :: P))
    rw [integral_add h₁ h₂, integral_const_mul, KleinResidualQuadraticMoments.integral_eq_chi_mul_eval,
      ih, tableMoment, KleinResidualQuadraticMoments.eval_add,
      KleinResidualQuadraticMoments.eval_scale, Rat.cast_intCast]
    ring

/-- Combine like exponents before invoking the exact moment evaluator. -/
def productMoment (P R : List Term) : Pair :=
  tableMoment (KleinResidualPolynomialTable.normalize (multiply P R))

theorem integral_table_product (P R : List Term) :
    (∫ p in wedge chi, poly P (radial p, angular p) * poly R (radial p, angular p)) =
      chi * realValue (productMoment P R) := by
  unfold productMoment
  rw [← integral_table]
  simp_rw [KleinResidualPolynomialTable.eval_normalize, eval_multiply]

private def momentTerm (t : Term) : ℝ := (t.2.2 : ℝ) * realValue (M t.1 t.2.1)

private theorem eval_tableMoment_sum (P : List Term) :
    realValue (tableMoment P) = (P.map momentTerm).sum := by
  induction P with
  | nil => simp [tableMoment, KleinResidualQuadraticMoments.eval]
  | cons t P ih =>
    rcases t with ⟨i, j, c⟩
    simp only [tableMoment, List.map_cons, List.sum_cons, KleinResidualQuadraticMoments.eval_add,
      KleinResidualQuadraticMoments.eval_scale, Rat.cast_intCast, momentTerm, ih]

/-- The moment of a product as nested sums over the two coefficient lists. -/
theorem eval_productMoment_bilinear (P R : List Term) :
    realValue (productMoment P R) =
      (P.map fun t => (R.map fun u => ((t.2.2 * u.2.2 : ℤ) : ℝ) *
        realValue (M (t.1 + u.1) (t.2.1 + u.2.1))).sum).sum := by
  have h : realValue (productMoment P R) = realValue (tableMoment (multiply P R)) := by
    apply mul_left_cancel₀ chi_pos.ne'
    rw [← integral_table_product, ← integral_table]
    simp_rw [eval_multiply]
  rw [h, eval_tableMoment_sum]
  clear h
  induction P with
  | nil => rfl
  | cons t P ih =>
    rcases t with ⟨i, j, c⟩
    change (((multiplyRow i j c R ++ multiply P R).map momentTerm).sum : ℝ) = _
    simp only [List.map_append, List.sum_append, List.map_cons, List.sum_cons, ih]
    rw [multiplyRow, List.map_map]
    congr 1

private theorem eval_productMoment_comm (P R : List Term) :
    realValue (productMoment P R) = realValue (productMoment R P) := by
  apply mul_left_cancel₀ chi_pos.ne'
  simp_rw [← integral_table_product, mul_comm]

private theorem eval_productMoment_append (P S R : List Term) :
    realValue (productMoment (P ++ S) R) =
      realValue (productMoment P R) + realValue (productMoment S R) := by
  apply mul_left_cancel₀ chi_pos.ne'
  rw [mul_add]
  simp_rw [← integral_table_product, KleinResidualPolynomialTable.eval_append, add_mul]
  exact integral_add
    (integrableOn_wedge chi_pos ((continuous_table P).mul (continuous_table R)))
    (integrableOn_wedge chi_pos ((continuous_table S).mul (continuous_table R)))

private theorem eval_productMoment_flatten_left (Ps : List (List Term)) (R : List Term) :
    realValue (productMoment Ps.flatten R) =
      (Ps.map fun P => realValue (productMoment P R)).sum := by
  induction Ps with
  | nil =>
    simp [List.flatten, productMoment, multiply, KleinResidualPolynomialTable.normalize,
      tableMoment, KleinResidualQuadraticMoments.eval]
  | cons P Ps ih =>
    change realValue (productMoment (P ++ Ps.flatten) R) =
      realValue (productMoment P R) + (Ps.map fun Q => realValue (productMoment Q R)).sum
    rw [eval_productMoment_append, ih]

/-- Integral equality for separately checked products of coefficient blocks. -/
theorem eval_productMoment_flatten (Ps Rs : List (List Term)) :
    realValue (productMoment Ps.flatten Rs.flatten) =
      (Ps.map fun P => (Rs.map fun R => realValue (productMoment P R)).sum).sum := by
  rw [eval_productMoment_flatten_left]
  congr 1
  apply List.map_congr_left
  intro P _
  rw [eval_productMoment_comm P Rs.flatten, eval_productMoment_flatten_left]
  congr 1
  exact List.map_congr_left (fun R _ => eval_productMoment_comm R P)

/-- Exact pair for the scaled mass. -/
def massMoment : Pair := productMoment q q

/-- Exact pair for the scaled residual square. The cross term contributes
the coefficient of the square root. -/
def residualMoment : Pair :=
  pairAdd (pairAdd (productMoment a a) (pairScale 2 (productMoment b b)))
    (KleinResidualQuadraticMoments.mul ⟨0, 2⟩ (productMoment a b))

local notation "Q" => KleinResidualSideMass.sidePolynomial
local notation "L" => KleinResidualSideLoad.sideLoad zStar
local notation "K" => (residualScale : ℝ) * trialScale

theorem massMoment_integral :
    chi * realValue massMoment = trialScale ^ 2 * ∫ p in wedge chi, Q p ^ 2 := by
  rw [massMoment, ← integral_table_product, ← integral_const_mul]
  apply congrArg (fun f : Plane → ℝ => ∫ p in wedge chi, f p)
  funext p
  rw [KleinResidualPolynomialTable.eval_q]
  change (trialScale * Q p) * (trialScale * Q p) = trialScale ^ 2 * Q p ^ 2
  ring

theorem residualMoment_integral :
    chi * realValue residualMoment = K ^ 2 * ∫ p in wedge chi, L p ^ 2 := by
  let A (p : Plane) := poly a (radial p, angular p)
  let B (p : Plane) := poly b (radial p, angular p)
  have hA : Continuous A := continuous_table a
  have hB : Continuous B := continuous_table b
  have hAA : IntegrableOn (fun p => A p * A p) (wedge chi) :=
    integrableOn_wedge chi_pos (hA.mul hA)
  have hBB : IntegrableOn (fun p => 2 * (B p * B p)) (wedge chi) :=
    integrableOn_wedge chi_pos ((hB.mul hB).const_mul 2)
  have hAB : IntegrableOn (fun p => (2 * Real.sqrt 2) * (A p * B p)) (wedge chi) :=
    integrableOn_wedge chi_pos ((hA.mul hB).const_mul (2 * Real.sqrt 2))
  have he (p : Plane) : K ^ 2 * L p ^ 2 =
      (A p * A p + 2 * (B p * B p)) + (2 * Real.sqrt 2) * (A p * B p) := by
    dsimp only [A, B]
    rw [KleinResidualPolynomialTable.eval_a, KleinResidualPolynomialTable.eval_b,
      KleinResidualInvariantLoad.sideLoad_eq]
    change K ^ 2 *
      (KleinResidualInvariantLoad.residualA zStar (radial p, angular p) +
        Real.sqrt 2 * KleinResidualInvariantLoad.residualB (radial p, angular p)) ^ 2 = _
    have h : Real.sqrt (2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    linear_combination
      (K ^ 2 * KleinResidualInvariantLoad.residualB (radial p, angular p) ^ 2) * h
  rw [← integral_const_mul]
  simp_rw [he]
  have h₁ : (∫ p in wedge chi, (A p * A p + 2 * (B p * B p)) +
        (2 * Real.sqrt 2) * (A p * B p)) =
      (∫ p in wedge chi, A p * A p + 2 * (B p * B p)) +
        ∫ p in wedge chi, (2 * Real.sqrt 2) * (A p * B p) :=
    integral_add (hAA.add hBB) hAB
  have h₂ : (∫ p in wedge chi, A p * A p + 2 * (B p * B p)) =
      (∫ p in wedge chi, A p * A p) + ∫ p in wedge chi, 2 * (B p * B p) :=
    integral_add hAA hBB
  rw [h₁, h₂, integral_const_mul, integral_const_mul]
  change _ = (∫ p in wedge chi, poly a (radial p, angular p) * poly a (radial p, angular p)) +
    2 * (∫ p in wedge chi, poly b (radial p, angular p) * poly b (radial p, angular p)) +
    (2 * Real.sqrt 2) * ∫ p in wedge chi, poly a (radial p, angular p) * poly b (radial p, angular p)
  rw [integral_table_product, integral_table_product, integral_table_product]
  unfold residualMoment
  simp only [KleinResidualQuadraticMoments.eval_add, KleinResidualQuadraticMoments.eval_mul,
    KleinResidualQuadraticMoments.eval_scale, Rat.cast_ofNat]
  simp only [KleinResidualQuadraticMoments.eval, Rat.cast_zero, Rat.cast_ofNat, zero_add]
  ring

/-- Both sides of the finite comparison use the same normalizing constants.
This declaration isolates the remaining exact calculation. -/
theorem wedge_bound_of_pair_comparison
    (h : pairLt residualMoment
      (pairScale ((23 : ℚ) / 10 ^ 16 * ((residualScale : ℤ) : ℚ) ^ 2) massMoment) = true) :
    (∫ p in wedge chi, KleinResidualSideLoad.sideLoad (3.83888726 : ℝ) p ^ 2) ≤
      (23 / 10 ^ 16 : ℝ) * ∫ p in wedge chi, Q p ^ 2 := by
  have ht : 0 < K ^ 2 := by norm_num [residualScale, trialScale]
  have hp := KleinResidualQuadraticMoments.lt_iff _ _ |>.mp h
  rw [KleinResidualQuadraticMoments.eval_scale] at hp
  have hs := mul_lt_mul_of_pos_left hp chi_pos
  have hscaled : K ^ 2 * (∫ p in wedge chi, L p ^ 2) <
      K ^ 2 * ((23 / 10 ^ 16 : ℝ) * ∫ p in wedge chi, Q p ^ 2) := by
    calc
      _ = chi * realValue residualMoment := residualMoment_integral.symm
      _ < (((23 : ℚ) / 10 ^ 16 * ((residualScale : ℤ) : ℚ) ^ 2 : ℚ) : ℝ) *
          (chi * realValue massMoment) := by
        simpa only [mul_left_comm chi] using hs
      _ = _ := by rw [massMoment_integral]; push_cast; ring
  have hz : zStar = (3.83888726 : ℝ) := by norm_num [zStar]
  simpa only [hz] using ((mul_lt_mul_iff_right₀ ht).mp hscaled).le

end Bolza.KYBall.KleinResidualCertificate

#print axioms Bolza.KYBall.KleinResidualCertificate.integral_table
#print axioms Bolza.KYBall.KleinResidualCertificate.integral_table_product

#print axioms Bolza.KYBall.KleinResidualCertificate.massMoment_integral
#print axioms Bolza.KYBall.KleinResidualCertificate.residualMoment_integral
#print axioms Bolza.KYBall.KleinResidualCertificate.wedge_bound_of_pair_comparison
#print axioms Bolza.KYBall.KleinResidualCertificate.eval_productMoment_flatten
#print axioms Bolza.KYBall.KleinResidualCertificate.eval_productMoment_bilinear
