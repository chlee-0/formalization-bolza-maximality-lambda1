/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.KleinResidualIntegerMoments

/-! The positive integer gap gives the exact finite sign comparison. -/

namespace Bolza.KYBall.KleinResidualIntegerComparison

set_option autoImplicit false

open KleinResidualPolynomialTable (q a b residualScale)
open KleinResidualCertificate (productMoment massMoment residualMoment)
open KleinResidualIntegerMoments (IntPair bilinear)

local notation "value" => KleinResidualIntegerMoments.eval
local notation "addI" => KleinResidualIntegerMoments.add
local notation "scaleI" => KleinResidualIntegerMoments.scale
local notation "mulI" => KleinResidualIntegerMoments.mul
local notation "valueQ" => KleinResidualQuadraticMoments.eval
local notation "scaleQ" => KleinResidualQuadraticMoments.scale

private def residual (get : ℕ → ℕ → IntPair) : IntPair :=
  addI (addI (bilinear get a a) (scaleI 2 (bilinear get b b)))
    (mulI (0, 2) (bilinear get a b))

def gap (get : ℕ → ℕ → IntPair) : IntPair :=
  addI (scaleI (23 * residualScale ^ 2) (bilinear get q q))
    (scaleI (-10 ^ 16) (residual get))

/-- Strict positivity for the opposite-sign case occurring in the exported pair. -/
theorem eval_pos_of_square (p : IntPair) (hp : p.1 ≤ 0) (hq : 0 ≤ p.2)
    (hsq : p.1 ^ 2 < 2 * p.2 ^ 2) : 0 < value p := by
  have hx : 0 ≤ -(p.1 : ℝ) := neg_nonneg.mpr (by exact_mod_cast hp)
  have hy : 0 ≤ (p.2 : ℝ) * Real.sqrt 2 :=
    mul_nonneg (by exact_mod_cast hq) (Real.sqrt_nonneg _)
  have hs : (-(p.1 : ℝ)) ^ 2 < ((p.2 : ℝ) * Real.sqrt 2) ^ 2 := by
    rw [neg_sq, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), mul_comm ((p.2 : ℝ) ^ 2) 2]
    exact_mod_cast hsq
  unfold KleinResidualIntegerMoments.eval
  linarith only [(sq_lt_sq₀ hx hy).mp hs]

/-- If the integer moment lookup has the stated common scale at the used
indices, an exact sign check on its integer gap proves the wedge comparison. -/
theorem comparison_of_gap (get : ℕ → ℕ → IntPair) (D : ℤ) (hD : 0 < D)
    (h : ∀ t ∈ q ++ a ++ b, ∀ u ∈ q ++ a ++ b,
      value (get (t.1 + u.1) (t.2.1 + u.2.1)) = (D : ℝ) *
        valueQ (KleinResidualQuadraticMoments.M (t.1 + u.1) (t.2.1 + u.2.1)))
    (hgap : 0 < value (gap get)) :
    KleinResidualQuadraticMoments.lt residualMoment
      (scaleQ ((23 : ℚ) / 10 ^ 16 * (residualScale : ℚ) ^ 2) massMoment) = true := by
  have H (P R : List KleinResidualPolynomialTable.Term)
      (hP : ∀ t ∈ P, t ∈ q ++ a ++ b) (hR : ∀ t ∈ R, t ∈ q ++ a ++ b) :
      value (bilinear get P R) = (D : ℝ) * valueQ (productMoment P R) :=
    KleinResidualIntegerMoments.eval_bilinear get D P R
      (fun t ht u hu => h t (hP t ht) u (hR u hu))
  have hq (t) (ht : t ∈ q) : t ∈ q ++ a ++ b := by simp [ht]
  have ha (t) (ht : t ∈ a) : t ∈ q ++ a ++ b := by simp [ht]
  have hb (t) (ht : t ∈ b) : t ∈ q ++ a ++ b := by simp [ht]
  have hQ : value (bilinear get q q) = (D : ℝ) * valueQ massMoment := H q q hq hq
  have hR : value (residual get) = (D : ℝ) * valueQ residualMoment := by
    simp only [residual, residualMoment, KleinResidualIntegerMoments.eval_add,
      KleinResidualIntegerMoments.eval_mul, KleinResidualIntegerMoments.eval_scale,
      KleinResidualQuadraticMoments.eval_add, KleinResidualQuadraticMoments.eval_mul,
      KleinResidualQuadraticMoments.eval_scale, H a a ha ha, H b b hb hb, H a b ha hb]
    norm_num [KleinResidualIntegerMoments.eval, KleinResidualQuadraticMoments.eval] <;> ring
  rw [gap, KleinResidualIntegerMoments.eval_add, KleinResidualIntegerMoments.eval_scale,
    KleinResidualIntegerMoments.eval_scale, hQ, hR] at hgap
  apply (KleinResidualQuadraticMoments.lt_iff _ _).mpr
  rw [KleinResidualQuadraticMoments.eval_scale, ← sub_pos]
  have hscale : 0 < (D : ℝ) * 10 ^ 16 := mul_pos (by exact_mod_cast hD) (by norm_num)
  apply pos_of_mul_pos_right ?_ hscale.le
  convert hgap using 1 <;> push_cast <;> ring

/-- Assemble the gap from four independently checked products. -/
theorem gap_eq_of_products (get : ℕ → ℕ → IntPair) (Q A B C : IntPair)
    (hQ : bilinear get q q = Q) (hA : bilinear get a a = A)
    (hB : bilinear get b b = B) (hC : bilinear get a b = C) :
    gap get = addI (scaleI (23 * residualScale ^ 2) Q)
      (scaleI (-10 ^ 16) (addI (addI A (scaleI 2 B)) (mulI (0, 2) C))) := by
  rw [gap, residual, hQ, hA, hB, hC]

end Bolza.KYBall.KleinResidualIntegerComparison

#print axioms Bolza.KYBall.KleinResidualIntegerComparison.eval_pos_of_square
#print axioms Bolza.KYBall.KleinResidualIntegerComparison.comparison_of_gap
#print axioms Bolza.KYBall.KleinResidualIntegerComparison.gap_eq_of_products
