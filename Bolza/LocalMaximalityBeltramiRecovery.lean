/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.InnerProductSpace.PiL2
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 300000
namespace Bolza.LocalMaximalityBeltramiRecovery
open Complex Set
open scoped ComplexConjugate ContDiff
/-- Actual complex unit vectors recover both components of a Beltrami coefficient. -/
theorem components (mu : ℂ) :
    inner ℝ (1+mu*conj (1:ℂ)) (1+mu*conj (1:ℂ))-
      inner ℝ (I+mu*conj I) (I+mu*conj I)=4*mu.re ∧
    inner ℝ (1+mu*conj (1:ℂ)) (I+mu*conj I)=2*mu.im := by
  constructor <;>
    simp only [Complex.inner,Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,
      Complex.conj_re,Complex.conj_im,Complex.one_re,Complex.one_im,Complex.I_re,Complex.I_im] <;>
    norm_num <;> ring


/-- Pointwise reconstruction uses the real metric convention g0=rho*|dz|².
No division by a component or norm of mu occurs. -/
theorem recovery (mu : ℂ) (t : ℝ) (ht : t ≠ 0) :
    (((t*inner ℝ (1+mu*conj (1:ℂ)) (1+mu*conj (1:ℂ))-
        t*inner ℝ (I+mu*conj I) (I+mu*conj I) : ℝ) : ℂ)+
      ((2*(t*inner ℝ (1+mu*conj (1:ℂ)) (I+mu*conj I)) : ℝ) : ℂ)*I)/
      ((4*t : ℝ) : ℂ)=mu := by
  have h := components mu
  have hd : t*inner ℝ (1+mu*conj (1:ℂ)) (1+mu*conj (1:ℂ))-
      t*inner ℝ (I+mu*conj I) (I+mu*conj I)=4*t*mu.re := by
    rw [← mul_sub,h.1]
    ring
  have hc : 2*(t*inner ℝ (1+mu*conj (1:ℂ)) (I+mu*conj I))=4*t*mu.im := by
    rw [h.2]
    ring
  rw [hd,hc]
  apply (div_eq_iff (by exact_mod_cast (mul_ne_zero (by norm_num : (4:ℝ)≠0) ht))).mpr
  apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im] <;> ring

/-- A smooth real Gram field with a nonzero real scale gives a smooth complex recovery. -/
theorem recovery_smooth {U : Set ℂ} (H00 H11 H01 t : ℂ → ℝ)
    (h00 : ContDiffOn ℝ ∞ H00 U) (h11 : ContDiffOn ℝ ∞ H11 U)
    (h01 : ContDiffOn ℝ ∞ H01 U) (ht : ContDiffOn ℝ ∞ t U)
    (hne : ∀ z ∈ U,t z ≠ 0) :
    ContDiffOn ℝ ∞ (fun z => (((H00 z-H11 z : ℝ) : ℂ)+
      ((2*H01 z : ℝ) : ℂ)*I)/((4*t z : ℝ) : ℂ)) U := by
  have lift {f : ℂ → ℝ} (hf : ContDiffOn ℝ ∞ f U) :
      ContDiffOn ℝ ∞ (fun z => (f z : ℂ)) U :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn hf
  have hnum : ContDiffOn ℝ ∞ (fun z => (((H00 z-H11 z : ℝ) : ℂ)+
      ((2*H01 z : ℝ) : ℂ)*I)) U :=
    (lift (h00.sub h11)).add ((lift (contDiffOn_const.mul h01)).mul contDiffOn_const)
  have hden : ContDiffOn ℝ ∞ (fun z => (4*t z : ℝ)) U := contDiffOn_const.mul ht
  have hinv := hden.inv (fun z hz => mul_ne_zero (by norm_num : (4:ℝ)≠0) (hne z hz))
  have H := hnum.mul (lift hinv)
  simpa only [Pi.inv_apply,Complex.ofReal_inv,div_eq_mul_inv] using H
end Bolza.LocalMaximalityBeltramiRecovery
run_cmd do
  for n in [``Bolza.LocalMaximalityBeltramiRecovery.components,
      ``Bolza.LocalMaximalityBeltramiRecovery.recovery,
      ``Bolza.LocalMaximalityBeltramiRecovery.recovery_smooth] do
    let i ← Lean.getConstInfo n
    if i.type.hasSorry then Lean.throwError m!"{n}: recovery in type"
    if let some e := i.value? then
      if e.hasSorry then Lean.throwError m!"{n}: recovery in body"
