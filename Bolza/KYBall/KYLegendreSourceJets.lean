/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartVertexRationalBrackets

/-!
Finite source-coefficient evaluation and real derivative bounds for the
ordinary Legendre polynomial. The generic arguments are extracted from
`ThinPartVertexHomogeneousLegendre`, `ThinPartVertexSourceJets`, and
`ThinPartVertexSourceJetBounds` without their literal root and center tables.
-/

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Bolza.KYBall.KYLegendreSourceJets

open Set Polynomial
open ThinPartVertexRationalBrackets (ordinaryQ ordinaryQ_map eval_cast)
open ThinPartVertexLegendreOrthogonality (ordinary)

def horner : ℕ → (ℕ → ℤ) → ℚ → ℚ
  | 0, _, _ => 0
  | n + 1, a, x => (a 0 : ℚ) + x * horner n (fun k => a (k + 1)) x

def homogeneous : ℕ → (ℕ → ℤ) → ℤ → ℤ → ℤ
  | 0, _, _, _ => 0
  | n + 1, a, C, D => a 0 * D ^ (n + 1) + C * homogeneous n (fun k => a (k + 1)) C D

private theorem horner_sum (n : ℕ) (a : ℕ → ℤ) (x : ℚ) :
    horner n a x=∑k∈Finset.range n,(a k:ℚ)*x^k := by
  induction n generalizing a with
  | zero => simp [horner]
  | succ n ih =>
    rw [horner,ih,Finset.sum_range_succ']
    simp only [pow_zero,mul_one,Finset.mul_sum,pow_succ]
    have h : (∑ k∈Finset.range n,x*((a (k+1):ℚ)*x^k))=
        ∑ k∈Finset.range n,(a (k+1):ℚ)*(x^k*x) := by
      apply Finset.sum_congr rfl
      intro k hk
      ring
    rw [h]
    ring

private theorem homogeneous_identity (n : ℕ) (a : ℕ → ℤ) (C D : ℤ) (hD : D≠0) :
    horner n a ((C:ℚ)/D)*(D:ℚ)^n=(homogeneous n a C D:ℚ) := by
  induction n generalizing a with
  | zero => simp [horner,homogeneous]
  | succ n ih =>
    simp only [horner,homogeneous,Int.cast_add,Int.cast_mul,Int.cast_pow]
    rw [←ih]
    have hd : (D:ℚ)≠0 := by exact_mod_cast hD
    rw [pow_succ]
    field_simp

def fastCoefficient (n k : ℕ) : ℤ :=
  (-1) ^ k * (↑(n.descFactorial k / k.factorial) : ℤ) *
    (↑((n + k).descFactorial n / n.factorial) : ℤ)

private theorem fastCoefficient_eq (n k : ℕ) : fastCoefficient n k=
    (-1:ℤ)^k*(n.choose k)*((n+k).choose n) := by
  simp only [fastCoefficient,←Nat.choose_eq_descFactorial_div_factorial]

private noncomputable def sourcePolynomial (n : ℕ) (a : ℕ → ℤ) : ℚ[X] :=
  ∑ k∈Finset.range n,C (a k:ℚ)*X^k

def derivativeCoefficients (a : ℕ → ℤ) (k : ℕ) : ℤ :=
  a (k + 1) * (k + 1)

private theorem sourcePolynomial_eval (n : ℕ) (a : ℕ → ℤ) (x : ℚ) :
    (sourcePolynomial n a).eval x=horner n a x := by
  simp [sourcePolynomial,horner_sum,eval_finsetSum]

private theorem sourcePolynomial_derivative (n : ℕ) (a : ℕ → ℤ) :
    (sourcePolynomial (n+1) a).derivative=
      sourcePolynomial n (derivativeCoefficients a) := by
  simp only [sourcePolynomial,derivative_sum,derivative_C_mul_X_pow]
  rw [Finset.sum_range_succ']
  simp only [Nat.cast_zero,mul_zero,map_zero,zero_mul,add_zero,Nat.add_sub_cancel]
  apply Finset.sum_congr rfl
  intro k hk
  simp [derivativeCoefficients]

private theorem ordinary_sourcePolynomial (n : ℕ) : ordinaryQ n =
    (sourcePolynomial (n + 1) (fastCoefficient n)).comp (C (1/2) - C (1/2) * X) := by
  unfold ordinaryQ sourcePolynomial
  congr 1
  simp only [Polynomial.shiftedLegendre, Polynomial.map_sum, Polynomial.map_mul,
    Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X, fastCoefficient_eq] <;> rfl

private theorem reverse_shift_derivative (p : ℚ[X]) :
    (p.comp (C (1/2)-C (1/2)*X)).derivative=
      C (-1/2)*p.derivative.comp (C (1/2)-C (1/2)*X) := by
  rw [derivative_comp]
  congr 1
  norm_num

def jetCoefficients : ℕ → (ℕ → ℤ) → (ℕ → ℤ)
  | 0, a => a
  | m + 1, a => derivativeCoefficients (jetCoefficients m a)

private theorem sourcePolynomial_derivative_all (n : ℕ) (a : ℕ → ℤ) :
    (sourcePolynomial n a).derivative=
      sourcePolynomial (n-1) (derivativeCoefficients a) := by
  cases n with
  | zero => simp [sourcePolynomial]
  | succ n => simpa using sourcePolynomial_derivative n a

private theorem sourcePolynomial_jet (m n : ℕ) (a : ℕ → ℤ) :
    (derivative^[m]) (sourcePolynomial n a)=
      sourcePolynomial (n-m) (jetCoefficients m a) := by
  induction m with
  | zero => simp [jetCoefficients]
  | succ m ih =>
    rw [Function.iterate_succ_apply',ih,sourcePolynomial_derivative_all]
    simp [jetCoefficients,Nat.sub_sub]

private theorem reverse_shift_jet (p : ℚ[X]) (m : ℕ) :
    (derivative^[m]) (p.comp (C (1/2)-C (1/2)*X))=
      C ((-1/2)^m)*((derivative^[m]) p).comp (C (1/2)-C (1/2)*X) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply',ih,derivative_C_mul,reverse_shift_derivative]
    rw [Function.iterate_succ_apply',pow_succ,map_mul]
    ring

/-- All ordinary derivative orders, including orders above the degree. -/
theorem source_jet (n m : ℕ) (x : ℚ) :
    ((derivative^[m]) (ordinaryQ n)).eval x=
      (-1/2)^m*horner (n+1-m) (jetCoefficients m (fastCoefficient n)) ((1-x)/2) := by
  rw [ordinary_sourcePolynomial,reverse_shift_jet,sourcePolynomial_jet]
  simp only [eval_mul,eval_C,eval_comp,sourcePolynomial_eval]
  congr 2
  simp
  ring
/-- Positive integer scale for any genuine ordinary derivative order. -/
def jetScale (n m : ℕ) (D : ℤ) : ℤ := 2 ^ m * (2 * D) ^ (n + 1 - m)

theorem source_jet_homogeneous (n m : ℕ) (X D : ℤ) (hD : D≠0) :
    ((derivative^[m]) (ordinaryQ n)).eval ((X:ℚ)/D)*(jetScale n m D:ℚ)=
      ((-1:ℤ)^m*homogeneous (n+1-m) (jetCoefficients m (fastCoefficient n))
        (D-X) (2*D):ℚ) := by
  have ht : (1-(X:ℚ)/D)/2=((D-X:ℤ):ℚ)/((2*D:ℤ):ℚ) := by
    push_cast
    have hd : (D:ℚ)≠0 := by exact_mod_cast hD
    field_simp
  have hf : (-1/2:ℚ)^m*2^m=(-1:ℚ)^m := by
    rw [←mul_pow]
    norm_num
  rw [source_jet,ht]
  push_cast
  unfold jetScale
  push_cast
  calc
    _ = ((-1/2:ℚ)^m*2^m)*
        (horner (n+1-m) (jetCoefficients m (fastCoefficient n))
          (((D-X:ℤ):ℚ)/((2*D:ℤ):ℚ))*((2*D:ℤ):ℚ)^(n+1-m)) := by push_cast;ring
    _ = _ := by rw [hf,homogeneous_identity _ _ _ _ (mul_ne_zero (by norm_num) hD)]

def jetMass (n m : ℕ) : ℤ :=
  ∑ k ∈ Finset.range (n + 1 - m), |jetCoefficients m (fastCoefficient n) k|

private theorem source_jet_polynomial (n m : ℕ) :
    (derivative^[m]) (ordinaryQ n)=C ((-1/2)^m)*
      (sourcePolynomial (n+1-m) (jetCoefficients m (fastCoefficient n))).comp
        (C (1/2)-C (1/2)*X) := by
  rw [ordinary_sourcePolynomial,reverse_shift_jet,sourcePolynomial_jet]

theorem source_real_jet (n m : ℕ) (x : ℝ) :
    ((derivative^[m]) (ordinary n)).eval x=
      (-1/2)^m*∑ k∈Finset.range (n+1-m),
        (jetCoefficients m (fastCoefficient n) k:ℝ)*((1-x)/2)^k := by
  rw [←ordinaryQ_map,iterate_derivative_map,source_jet_polynomial]
  simp only [Polynomial.map_mul,Polynomial.map_C,Polynomial.map_comp,Polynomial.map_sub,
    Polynomial.map_X,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_comp]
  simp [sourcePolynomial,Polynomial.eval_finsetSum,Polynomial.map_sum]
  congr 1
  funext k
  congr 2
  ring

/-- A coarse finite integer source mass bounds every actual real jet on[-1,1]. -/
theorem real_jet_bound (n m : ℕ) (x : ℝ) (hx : x∈Icc (-1:ℝ) 1) :
    |((derivative^[m]) (ordinary n)).eval x|≤(jetMass n m:ℝ) := by
  rw [source_real_jet,abs_mul]
  have ht : 0≤(1-x)/2 ∧ (1-x)/2≤1 := ⟨by linarith [hx.2],by linarith [hx.1]⟩
  have hb : |(-1/2:ℝ)^m|≤1 := by
    rw [abs_pow]
    exact pow_le_one₀ (abs_nonneg _) (by norm_num)
  have hs : |∑ k∈Finset.range (n+1-m),
      (jetCoefficients m (fastCoefficient n) k:ℝ)*((1-x)/2)^k|≤(jetMass n m:ℝ) := by
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    unfold jetMass
    push_cast
    apply Finset.sum_le_sum
    intro k hk
    rw [abs_mul,abs_pow,abs_of_nonneg ht.1]
    exact (mul_le_mul_of_nonneg_left (pow_le_one₀ ht.1 ht.2) (abs_nonneg _)).trans_eq (mul_one _)
  exact (mul_le_mul hb hs (abs_nonneg _) (by norm_num)).trans_eq (one_mul _)

/-- Genuine real mean value on the stated closed interval. -/
theorem polynomial_change (p : ℝ[X]) (a b x y M : ℝ)
    (hx : x∈Icc a b) (hy : y∈Icc a b)
    (hM : ∀ t∈Icc a b,|p.derivative.eval t|≤M) :
    |p.eval x-p.eval y|≤M*|x-y| := by
  have h := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht => (p.hasDerivAt t).hasDerivWithinAt)
    (by intro t ht;simpa only [Real.norm_eq_abs] using hM t ht) hy hx
  simpa only [Real.norm_eq_abs] using h

/-- The real absolute first derivative at an integer ratio, with the producer's
homogeneous numerator and positive scale. -/
theorem first_abs_at_ratio (n : ℕ) (X D : ℤ) (hD : 0 < D) :
    |(ordinary n).derivative.eval ((X : ℝ) / (D : ℝ))| =
      (|(homogeneous n (jetCoefficients 1 (fastCoefficient n)) (D - X) (2 * D))| : ℝ) /
        (jetScale n 1 D : ℝ) := by
  have hs : (0 : ℚ) < (jetScale n 1 D : ℚ) := by
    unfold jetScale
    push_cast
    have hd : (0 : ℚ) < (D : ℚ) := by exact_mod_cast hD
    positivity
  have hd := source_jet_homogeneous n 1 X D (ne_of_gt hD)
  simp only [Function.iterate_one, Nat.add_sub_cancel, pow_one,
    neg_one_mul, Int.cast_neg, Int.cast_one] at hd
  have he : |(ordinaryQ n).derivative.eval ((X : ℚ) / (D : ℚ))| =
      (|(homogeneous n (jetCoefficients 1 (fastCoefficient n)) (D - X) (2 * D))| : ℚ) /
        (jetScale n 1 D : ℚ) := by
    apply (eq_div_iff hs.ne').mpr
    simpa only [abs_mul, abs_of_pos hs, abs_neg, Int.cast_abs] using
      congrArg (fun t : ℚ => |t|) hd
  have hx : (((X : ℚ) / (D : ℚ) : ℚ) : ℝ) = (X : ℝ) / (D : ℝ) := by
    simp only [Rat.cast_div, Rat.cast_intCast]
  rw [← hx, ← ordinaryQ_map, Polynomial.derivative_map, eval_cast, ← Rat.cast_abs, he] <;>
    simp only [Rat.cast_div, Rat.cast_abs, Rat.cast_intCast]

/-- A whole-bracket derivative band from the center value and the global
second-derivative mass on [-1, 1]. -/
theorem derivative_band_of_mass (n : ℕ) (a b c r H L U : ℝ)
    (hc : c ∈ Icc (-1 : ℝ) 1) (ha : -1 ≤ a) (hb : b ≤ 1)
    (hleft : c - r ≤ a) (hright : b ≤ c + r)
    (hH : (jetMass n 2 : ℝ) ≤ H)
    (hL : L ≤ |(ordinary n).derivative.eval c| - H * r)
    (hU : |(ordinary n).derivative.eval c| + H * r ≤ U) :
    ∀ t ∈ Icc a b, L ≤ |(ordinary n).derivative.eval t| ∧
      |(ordinary n).derivative.eval t| ≤ U := by
  intro t ht
  have hm (x : ℝ) (hx : x ∈ Icc (-1 : ℝ) 1) :
      |(ordinary n).derivative.derivative.eval x| ≤ H := by
    have h := real_jet_bound n 2 x hx
    change |(ordinary n).derivative.derivative.eval x| ≤ (jetMass n 2 : ℝ) at h
    exact h.trans hH
  have ht' : t ∈ Icc (-1 : ℝ) 1 := ⟨ha.trans ht.1, ht.2.trans hb⟩
  have hpos : 0 ≤ H := (abs_nonneg _).trans (hm c hc)
  have hdist : |t - c| ≤ r := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hchange := polynomial_change (ordinary n).derivative (-1) 1 t c H ht' hc hm
  have he := hchange.trans (mul_le_mul_of_nonneg_left hdist hpos)
  have hlo := abs_sub_abs_le_abs_sub ((ordinary n).derivative.eval c)
    ((ordinary n).derivative.eval t)
  rw [abs_sub_comm ((ordinary n).derivative.eval c)] at hlo
  have hhi := abs_add_le ((ordinary n).derivative.eval t - (ordinary n).derivative.eval c)
    ((ordinary n).derivative.eval c)
  rw [sub_add_cancel] at hhi
  constructor <;> linarith

end Bolza.KYBall.KYLegendreSourceJets
