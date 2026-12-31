/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Calculus.FDeriv.Mul
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 400000
namespace Bolza.LocalMaximalityHolomorphicDefect
open Complex
open scoped ComplexConjugate

/-- Complex differentiability gives the real CR identities, with both directions explicit. -/
theorem complex_CR (F : ℂ → ℂ) (z : ℂ) (hF : DifferentiableAt ℂ F z) :
    fderiv ℝ (fun w => (F w).re) z 1 = fderiv ℝ (fun w => (F w).im) z I ∧
    fderiv ℝ (fun w => (F w).im) z 1 = -fderiv ℝ (fun w => (F w).re) z I := by
  have hd := hF.hasDerivAt.complexToReal_fderiv
  have hr := (reCLM.hasFDerivAt).comp z hd
  have hi := (imCLM.hasFDerivAt).comp z hd
  have hr' : fderiv ℝ (fun w => (F w).re) z = reCLM.comp (deriv F z • (1 : ℂ →L[ℝ] ℂ)) :=
    hr.fderiv
  have hi' : fderiv ℝ (fun w => (F w).im) z = imCLM.comp (deriv F z • (1 : ℂ →L[ℝ] ℂ)) :=
    hi.fderiv
  rw [hr',hi']
  simp [ContinuousLinearMap.comp_apply,Complex.mul_re,Complex.mul_im]

/-- Product differentiation identifies the actual uncancelled coefficients.
The positive scale is the metric coefficient R, with no division by mu. -/
theorem weighted_defect (R a b : ℂ → ℝ) (z : ℂ)
    (hR : DifferentiableAt ℝ R z) (ha : DifferentiableAt ℝ a z)
    (hb : DifferentiableAt ℝ b z) (hne : R z ≠ 0) :
    let u := fderiv ℝ R z 1/(2*R z)
    let v := fderiv ℝ R z I/(2*R z)
    let d0 := fderiv ℝ b z 1-fderiv ℝ a z I+2*u*b z-2*v*a z
    let d1 := -fderiv ℝ a z 1-fderiv ℝ b z I-2*u*a z-2*v*b z
    R z*d0 = fderiv ℝ (fun w => R w*b w) z 1-fderiv ℝ (fun w => R w*a w) z I ∧
    R z*d1 = -(fderiv ℝ (fun w => R w*a w) z 1+fderiv ℝ (fun w => R w*b w) z I) := by
  have hra : fderiv ℝ (fun w => R w*a w) z = R z • fderiv ℝ a z+a z • fderiv ℝ R z :=
    (hR.hasFDerivAt.mul ha.hasFDerivAt).fderiv
  have hrb : fderiv ℝ (fun w => R w*b w) z = R z • fderiv ℝ b z+b z • fderiv ℝ R z :=
    (hR.hasFDerivAt.mul hb.hasFDerivAt).fderiv
  dsimp only
  rw [hra,hrb]
  simp only [IsAddApply.add_apply,IsSMulApply.smul_apply,smul_eq_mul]
  constructor <;> field_simp [hne] <;> ring

/-- Holomorphicity of the literal R*conj(mu), not real smoothness alone,
annihilates the two real covariant-defect coefficients. -/
theorem holomorphic_defect_zero (R : ℂ → ℝ) (m : ℂ → ℂ) (z : ℂ)
    (hR : DifferentiableAt ℝ R z) (hm : DifferentiableAt ℝ m z) (hpos : 0<R z)
    (hhol : DifferentiableAt ℂ (fun w => (R w : ℂ)*conj (m w)) z) :
    let a : ℂ → ℝ := fun w => (m w).re
    let b : ℂ → ℝ := fun w => (m w).im
    let u := fderiv ℝ R z 1/(2*R z)
    let v := fderiv ℝ R z I/(2*R z)
    fderiv ℝ b z 1-fderiv ℝ a z I+2*u*b z-2*v*a z=0 ∧
    -fderiv ℝ a z 1-fderiv ℝ b z I-2*u*a z-2*v*b z=0 := by
  have ha := reCLM.differentiableAt.comp z hm
  have hb := imCLM.differentiableAt.comp z hm
  have H := complex_CR (fun w => (R w : ℂ)*conj (m w)) z hhol
  simp only [Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.conj_re,Complex.conj_im,zero_mul,sub_zero,add_zero] at H
  have hn : (fun w => R w * -(m w).im) = fun w => -(R w * (m w).im) := by
    funext w; ring
  have hn' : fderiv ℝ (fun w => -(R w * (m w).im)) z =
      -(fderiv ℝ (fun w => R w * (m w).im) z) := (hR.mul hb).hasFDerivAt.neg.fderiv
  simp only [hn,hn',neg_apply] at H
  have hd := weighted_defect R (fun w => (m w).re) (fun w => (m w).im) z hR ha hb (ne_of_gt hpos)
  dsimp only at hd ⊢
  constructor
  · exact (mul_eq_zero.mp (hd.1.trans (by linarith [H.2]))).resolve_left (ne_of_gt hpos)
  · exact (mul_eq_zero.mp (hd.2.trans (by linarith [H.1]))).resolve_left (ne_of_gt hpos)

end Bolza.LocalMaximalityHolomorphicDefect
run_cmd do
  for n in [``Bolza.LocalMaximalityHolomorphicDefect.complex_CR,
      ``Bolza.LocalMaximalityHolomorphicDefect.weighted_defect,
      ``Bolza.LocalMaximalityHolomorphicDefect.holomorphic_defect_zero] do
    let i ← Lean.getConstInfo n
    if i.type.hasSorry then Lean.throwError m!"{n}: recovery in type"
    if let some e := i.value? then
      if e.hasSorry then Lean.throwError m!"{n}: recovery in body"
