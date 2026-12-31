/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Lean.Elab.Tactic.Omega
public import Mathlib.Analysis.Normed.Group.FunctionSeries
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.Ring

/-! Ordinary (unweighted) trigonometric Chebyshev moments and positive symmetric rules.
No Legendre node or analytic coefficient law is assumed to have been constructed. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Bolza.ThinPartVertexGaussModes
open Set Real MeasureTheory

def mode (k : ℕ) (x : ℝ) : ℝ := cos ((k:ℝ)*arccos x)

theorem mode_continuous (k : ℕ) : Continuous (mode k) := by
  unfold mode
  fun_prop

theorem mode_bound (k : ℕ) (x : ℝ) : |mode k x|≤1 := abs_cos_le_one _

theorem mode_neg (k : ℕ) (x : ℝ) : mode k (-x)=(-1:ℝ)^k*mode k x := by
  unfold mode
  rw [arccos_neg,mul_sub,cos_nat_mul_pi_sub]

theorem mode_neg_even (m : ℕ) (x : ℝ) : mode (2*m) (-x)=mode (2*m) x := by
  simp [mode_neg,pow_mul]

theorem mode_neg_odd (m : ℕ) (x : ℝ) : mode (2*m+1) (-x) = -mode (2*m+1) x := by
  simp [mode_neg,pow_add,pow_mul]

theorem mode_cos (k : ℕ) (x : ℝ) (hx : x∈Icc 0 Real.pi) : mode k (cos x)=cos ((k:ℝ)*x) := by
  simp [mode,arccos_cos hx.1 hx.2]

theorem odd_integral (m : ℕ) : (∫ x in (-1:ℝ)..1,mode (2*m+1) x)=0 := by
  have h := intervalIntegral.integral_comp_neg (mode (2*m+1)) (a:=(-1:ℝ)) (b:=1)
  simp only [mode_neg_odd,intervalIntegral.integral_neg,neg_neg] at h
  linarith

theorem integral_sin_scaled (c : ℝ) (hc : c≠0) :
    (∫ x in (0:ℝ)..Real.pi,sin (c*x))=(1-cos (c*Real.pi))/c := by
  have hi : (∫ x in c*0..c*Real.pi,sin x)=cos (c*0)-cos (c*Real.pi) := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (a:=c*0) (b:=c*Real.pi) (f:=(-cos : ℝ → ℝ)) (f':=sin)
      (by intro x hx;simpa using (hasDerivAt_cos x).neg)
      (continuous_sin.intervalIntegrable _ _)
    simp only [Pi.neg_apply] at h
    linarith
  rw [intervalIntegral.integral_comp_mul_left sin hc,hi]
  simp [div_eq_mul_inv,mul_comm]

/-- Ordinary Chebyshev moments are derived through a smooth cosine substitution. -/
theorem even_integral (m : ℕ) (hm : 1≤m) :
    (∫ x in (-1:ℝ)..1,mode (2*m) x)=2/(1-(2*(m:ℝ))^2) := by
  have hc := intervalIntegral.integral_comp_mul_deriv
    (a:=(0:ℝ)) (b:=Real.pi) (f:=(-cos : ℝ → ℝ)) (f':=sin) (g:=mode (2*m))
    (by intro x hx;simpa using (hasDerivAt_cos x).neg)
    continuous_sin.continuousOn (mode_continuous (2*m))
  have he : (∫ x in (0:ℝ)..Real.pi,((mode (2*m)) ∘ (-cos : ℝ → ℝ)) x*sin x)=
      (∫ x in (0:ℝ)..Real.pi,cos ((2*(m:ℝ))*x)*sin x) := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le pi_pos.le] at hx
    simp only [Function.comp_apply,Pi.neg_apply,mode_neg_even,mode_cos _ _ hx,Nat.cast_mul,Nat.cast_ofNat]
  simp only [Pi.neg_apply,cos_zero,cos_pi,neg_neg] at hc
  rw [he] at hc
  rw [←hc]
  have hp : (fun x : ℝ => cos ((2*(m:ℝ))*x)*sin x)=
      fun x => (sin ((1+2*(m:ℝ))*x)+sin ((1-2*(m:ℝ))*x))/2 := by
    funext x
    rw [add_mul,sub_mul,one_mul,sin_add,sin_sub]
    ring
  rw [hp,intervalIntegral.integral_div,intervalIntegral.integral_add
    ((show Continuous (fun x : ℝ => sin ((1+2*(m:ℝ))*x)) from by fun_prop).intervalIntegrable _ _)
    ((show Continuous (fun x : ℝ => sin ((1-2*(m:ℝ))*x)) from by fun_prop).intervalIntegrable _ _),integral_sin_scaled _ (by
      have : (1:ℝ)≤m := by exact_mod_cast hm
      linarith),integral_sin_scaled _ (by
      have : (1:ℝ)≤m := by exact_mod_cast hm
      linarith)]
  have hcos : cos ((1+2*(m:ℝ))*Real.pi) = -1 := by
    rw [show (1+2*(m:ℝ))*Real.pi=((2*m+1:ℕ):ℝ)*Real.pi by push_cast;ring,
      cos_nat_mul_pi]
    norm_num [pow_add,pow_mul]
  have hcos' : cos ((1-2*(m:ℝ))*Real.pi) = -1 := by
    rw [sub_mul,one_mul,cos_sub,cos_pi,sin_pi]
    have h := cos_nat_mul_pi (2*m)
    simpa [pow_mul] using congrArg Neg.neg h
  rw [hcos,hcos']
  have hmr : (1:ℝ)≤m := by exact_mod_cast hm
  have ha : 1+2*(m:ℝ)≠0 := by linarith
  have hb : 1-2*(m:ℝ)≠0 := by linarith
  have hd : 1-(2*(m:ℝ))^2≠0 := by nlinarith
  apply (eq_div_iff hd).2
  rw [show 1-(2*(m:ℝ))^2=(1+2*(m:ℝ))*(1-2*(m:ℝ)) by ring]
  field_simp [ha,hb]
  ring

def rule (N : ℕ) (x w : Fin N → ℝ) (f : ℝ → ℝ) : ℝ := ∑ i,w i*f (x i)

theorem rule_bound (N : ℕ) (x w : Fin N → ℝ) (hw : ∀ i,0≤w i) (hs : ∑ i,w i=2)
    (f : ℝ → ℝ) (hf : ∀ i,|f (x i)|≤1) : |rule N x w f|≤2 := by
  unfold rule
  calc
    |∑ i,w i*f (x i)| ≤ ∑ i,|w i*f (x i)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i,w i := Finset.sum_le_sum (by
      intro i hi
      rw [abs_mul,abs_of_nonneg (hw i)]
      simpa using mul_le_mul_of_nonneg_left (hf i) (hw i))
    _ = 2 := hs

theorem rule_odd (N : ℕ) (x w : Fin N → ℝ) (sigma : Equiv.Perm (Fin N))
    (hx : ∀ i,x (sigma i) = -x i) (hw : ∀ i,w (sigma i)=w i)
    (f : ℝ → ℝ) (hf : ∀ t,f (-t) = -f t) : rule N x w f=0 := by
  have h := Fintype.sum_equiv sigma (fun i => w (sigma i)*f (x (sigma i)))
    (fun i => w i*f (x i)) (fun _ => rfl)
  simp only [hx,hw,hf,mul_neg,Finset.sum_neg_distrib] at h
  change -rule N x w f=rule N x w f at h
  linarith

theorem odd_mode_error (N : ℕ) (x w : Fin N → ℝ) (sigma : Equiv.Perm (Fin N))
    (hx : ∀ i,x (sigma i) = -x i) (hw : ∀ i,w (sigma i)=w i) (m : ℕ) :
    (∫ t in (-1:ℝ)..1,mode (2*m+1) t)-rule N x w (mode (2*m+1))=0 := by
  rw [odd_integral,rule_odd N x w sigma hx hw _ (mode_neg_odd m)]
  ring

/-- For every even degree at least4,the ordinary moment and positivity give32/15. -/
theorem even_mode_error (N : ℕ) (x w : Fin N → ℝ) (hw : ∀ i,0≤w i) (hs : ∑ i,w i=2)
    (m : ℕ) (hm : 2≤m) :
    |(∫ t in (-1:ℝ)..1,mode (2*m) t)-rule N x w (mode (2*m))|≤32/15 := by
  have hq := rule_bound N x w hw hs (mode (2*m)) (fun i => mode_bound _ _)
  have hmr : (2:ℝ)≤m := by exact_mod_cast hm
  have hp : 0<(2*(m:ℝ))^2-1 := by nlinarith
  have hd : 15≤(2*(m:ℝ))^2-1 := by nlinarith
  have hi : |(∫ t in (-1:ℝ)..1,mode (2*m) t)|≤2/15 := by
    rw [even_integral m (by omega)]
    have he : 2/(1-(2*(m:ℝ))^2)= -(2/((2*(m:ℝ))^2-1)) := by
      rw [show 1-(2*(m:ℝ))^2 = -((2*(m:ℝ))^2-1) by ring,div_neg]
    rw [he,abs_neg,abs_of_nonneg (by positivity)]
    apply (div_le_iff₀ hp).2
    nlinarith
  have hh := abs_add_le (∫ t in (-1:ℝ)..1,mode (2*m) t) (-rule N x w (mode (2*m)))
  rw [abs_neg] at hh
  change |(∫ t in (-1:ℝ)..1,mode (2*m) t)-rule N x w (mode (2*m))|≤_ at hh
  linarith

end Bolza.ThinPartVertexGaussModes
