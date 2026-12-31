/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartVertexGaussTensor
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.RingTheory.Polynomial.ShiftedLegendre

/-! Ordinary shifted Legendre orthogonality from literal Rodrigues data.
No root enumeration or finite quadrature law is postulated. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Bolza.ThinPartVertexLegendreOrthogonality
open Set Polynomial MeasureTheory

def shifted (n : ℕ) : ℝ[X] := (Polynomial.shiftedLegendre n).map (algebraMap ℤ ℝ)

def seed (n : ℕ) : ℝ[X] := (X*(1-X))^n

/-- Ordinary integration by parts for actual polynomial evaluations. -/
theorem polynomial_ibp (p q : ℝ[X]) (a b : ℝ) :
    (∫ x in a..b,p.eval x*q.derivative.eval x)=
      p.eval b*q.eval b-p.eval a*q.eval a-(∫ x in a..b,p.derivative.eval x*q.eval x) := by
  exact intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun x hx => p.hasDerivAt x) (fun x hx => q.hasDerivAt x)
    (p.derivative.continuous.intervalIntegrable a b) (q.derivative.continuous.intervalIntegrable a b)

/-- Repeated genuine IBP derives the high-derivative transfer with all boundary
terms explicitly zero. Integrability comes from polynomial continuity. -/
theorem repeated_ibp (n : ℕ) (p q : ℝ[X]) (a b : ℝ)
    (hz : ∀ k<n,((derivative^[k]) p).eval a=0 ∧ ((derivative^[k]) p).eval b=0) :
    (∫ x in a..b,((derivative^[n]) p).eval x*q.eval x)=
      (-1:ℝ)^n*(∫ x in a..b,p.eval x*((derivative^[n]) q).eval x) := by
  induction n generalizing q with
  | zero => simp
  | succ n ih =>
    have h := polynomial_ibp q ((derivative^[n]) p) a b
    have hn := hz n (by omega)
    rw [hn.1,hn.2,mul_zero,mul_zero,sub_self,zero_sub] at h
    have he : (∫ x in a..b,((derivative^[n+1]) p).eval x*q.eval x)=
        (∫ x in a..b,q.eval x*(((derivative^[n]) p).derivative).eval x) := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [Function.iterate_succ_apply']
      ring
    rw [he,h]
    have hi := ih q.derivative (fun k hk => hz k (by omega))
    have hc : (∫ x in a..b,q.derivative.eval x*((derivative^[n]) p).eval x)=
        (∫ x in a..b,((derivative^[n]) p).eval x*q.derivative.eval x) := by
      apply intervalIntegral.integral_congr
      intro x hx
      ring
    rw [hc,hi]
    rw [Function.iterate_succ_apply,pow_succ]
    ring

/-- The actual Rodrigues seed has the required endpoint multiplicity. -/
theorem seed_boundary (n k : ℕ) (hk : k<n) :
    ((derivative^[k]) (seed n)).eval 0=0 ∧ ((derivative^[k]) (seed n)).eval 1=0 := by
  have hd := Polynomial.pow_sub_dvd_iterate_derivative_pow (X*(1-X):ℝ[X]) n k
  rcases hd with ⟨q,hq⟩
  change ((derivative^[k]) ((X*(1-X):ℝ[X])^n)).eval 0=0 ∧
    ((derivative^[k]) ((X*(1-X):ℝ[X])^n)).eval 1=0
  rw [hq]
  have hp : n-k≠0 := by omega
  simp [Polynomial.eval_mul,Polynomial.eval_pow,hp]

/-- Map the pinned integer Rodrigues identity to the actual real polynomial. -/
theorem shifted_rodrigues (n : ℕ) :
    (n.factorial:ℝ[X])*shifted n=(derivative^[n]) (seed n) := by
  have h := congrArg (Polynomial.map (algebraMap ℤ ℝ))
    (Polynomial.factorial_mul_shiftedLegendre_eq n)
  simpa only [Polynomial.map_mul,Polynomial.map_natCast,←Polynomial.iterate_derivative_map,
    Polynomial.map_pow,Polynomial.map_sub,Polynomial.map_one,Polynomial.map_X,←mul_pow,shifted,seed] using h

/-- Ordinary Lebesgue orthogonality on[0,1],derived from actual Rodrigues data. -/
theorem shifted_orthogonal (n : ℕ) (q : ℝ[X]) (hq : q.natDegree<n) :
    (∫ x in (0:ℝ)..1,(shifted n).eval x*q.eval x)=0 := by
  have h := repeated_ibp n (seed n) q 0 1 (seed_boundary n)
  rw [Polynomial.iterate_derivative_eq_zero hq] at h
  simp only [Polynomial.eval_zero,mul_zero,intervalIntegral.integral_zero,mul_zero] at h
  rw [←shifted_rodrigues] at h
  simp only [Polynomial.eval_mul,Polynomial.eval_natCast,mul_assoc,
    intervalIntegral.integral_const_mul] at h
  exact (mul_eq_zero.mp h).resolve_left (by exact_mod_cast Nat.factorial_ne_zero n)

/-- Reverse shift fixes the ordinary P_n(1)=1 convention, including odd degrees. -/
def ordinary (n : ℕ) : ℝ[X] := (shifted n).comp (C (1/2)-C (1/2)*X)

theorem ordinary_eval (n : ℕ) (x : ℝ) :
    (ordinary n).eval x=(shifted n).eval ((1-x)/2) := by
  simp only [ordinary,Polynomial.eval_comp,Polynomial.eval_sub,Polynomial.eval_C,
    Polynomial.eval_mul,Polynomial.eval_X]
  congr 1
  ring

theorem shifted_degree (n : ℕ) : (shifted n).natDegree=n := by
  rw [shifted,Polynomial.natDegree_map_eq_of_injective
    (show Function.Injective (algebraMap ℤ ℝ) from Int.cast_injective),Polynomial.natDegree_shiftedLegendre]

theorem ordinary_degree (n : ℕ) : (ordinary n).natDegree=n := by
  rw [ordinary,Polynomial.natDegree_comp,shifted_degree]
  have ht : (C (1/2)-C (1/2)*X : ℝ[X]).natDegree=1 := by
    apply Polynomial.natDegree_eq_of_degree_eq_some
    rw [Polynomial.degree_sub_eq_right_of_degree_lt]
    · simp
    · norm_num [Polynomial.degree_mul]
  rw [ht,mul_one]

theorem shifted_zero (n : ℕ) : (shifted n).eval 0=1 := by
  rw [←Polynomial.coeff_zero_eq_eval_zero,shifted,Polynomial.coeff_map,Polynomial.coeff_shiftedLegendre]
  norm_num

theorem ordinary_one (n : ℕ) : (ordinary n).eval 1=1 := by
  rw [ordinary_eval]
  norm_num only [sub_self,zero_div]
  exact shifted_zero n

theorem shifted_symmetry (n : ℕ) (x : ℝ) :
    (shifted n).eval x=(-1:ℝ)^n*(shifted n).eval (1-x) := by
  simpa only [Polynomial.aeval_def,Polynomial.eval₂_eq_eval_map,shifted] using
    Polynomial.shiftedLegendre_eval_symm n x

theorem ordinary_parity (n : ℕ) (x : ℝ) :
    (ordinary n).eval (-x)=(-1:ℝ)^n*(ordinary n).eval x := by
  rw [ordinary_eval,ordinary_eval]
  have h := shifted_symmetry n ((1-(-x))/2)
  have he : 1-(1-(-x))/2=(1-x)/2 := by ring
  rwa [he] at h

theorem ordinary_neg_one (n : ℕ) : (ordinary n).eval (-1)=(-1:ℝ)^n := by
  rw [ordinary_parity,ordinary_one,mul_one]

/-- The actual ordinary polynomial is orthogonal to every lower-degree real
polynomial for unweighted Lebesgue integration on[-1,1]. -/
theorem ordinary_orthogonal (n : ℕ) (q : ℝ[X]) (hq : q.natDegree<n) :
    (∫ x in (-1:ℝ)..1,(ordinary n).eval x*q.eval x)=0 := by
  let Q : ℝ[X] := q.comp (1-C 2*X)
  have hd : Q.natDegree<n := by
    have ht : (1-C 2*X : ℝ[X]).natDegree≤1 := by
      apply (Polynomial.natDegree_sub_le _ _).trans
      apply max_le
      · simp
      · apply (Polynomial.natDegree_mul_le).trans
        norm_num
    exact (Polynomial.natDegree_comp_le.trans
      (Nat.mul_le_mul_left q.natDegree ht)).trans_lt (by simpa using hq)
  have h := shifted_orthogonal n Q hd
  have he : (fun y : ℝ => (shifted n).eval y*Q.eval y)=
      (fun y : ℝ => (shifted n).eval y*q.eval (1-2*y)) := by
    funext y
    simp [Q]
  rw [he] at h
  have hc := intervalIntegral.integral_comp_mul_add
    (fun y : ℝ => (shifted n).eval y*q.eval (1-2*y))
    (a:=(-1:ℝ)) (b:=1) (c:=(-1/2:ℝ)) (by norm_num) (1/2)
  have hc' : (∫ x in (-1:ℝ)..1,(shifted n).eval ((-1/2)*x+1/2)*q.eval (1-2*((-1/2)*x+1/2)))=
      (-2:ℝ)*(∫ y in (1:ℝ)..0,(shifted n).eval y*q.eval (1-2*y)) := by
    convert hc using 1 <;> norm_num
  have hr : (∫ y in (1:ℝ)..0,(shifted n).eval y*q.eval (1-2*y))=0 := by
    rw [intervalIntegral.integral_symm,h,neg_zero]
  rw [hr,mul_zero] at hc'

  calc
    _=(∫ x in (-1:ℝ)..1,(shifted n).eval ((-1/2)*x+1/2)*q.eval (1-2*((-1/2)*x+1/2))) := by
      apply intervalIntegral.integral_congr
      intro x hx
      dsimp only
      rw [ordinary_eval]
      congr 1 <;> congr 1 <;> ring
    _=0 := hc'

/-- The odd-degree sign is tested on the literal first two ordinary polynomials. -/
theorem ordinary_low_degrees : ordinary 0=1 ∧ ordinary 1=X := by
  constructor <;> apply Polynomial.funext <;> intro x <;> rw [ordinary_eval]
  · norm_num [shifted,Polynomial.shiftedLegendre,Finset.sum_range_succ,Nat.choose]
  · norm_num [shifted,Polynomial.shiftedLegendre,Finset.sum_range_succ,Nat.choose]
    ring

theorem ordinary_two_eval (t : ℝ) : (ordinary 2).eval t=(3*t^2-1)/2 := by
  rw [ordinary_eval]
  norm_num [shifted,Polynomial.shiftedLegendre,Finset.sum_range_succ,Nat.choose]
  ring

end Bolza.ThinPartVertexLegendreOrthogonality
