/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.LocalMaximalityVolumeDensity
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000
namespace Bolza.LocalMaximalityConformalAlgebra
open Complex
open scoped ComplexConjugate
/-- Equal-length orthogonal vectors in the real complex plane have opposite squares. -/
theorem orthogonal_squares (z w : ℂ)
    (he : inner ℝ z z = inner ℝ w w) (ho : inner ℝ z w = 0) :
    z^2+w^2=0 := by
  simp only [Complex.inner,Complex.mul_re,Complex.conj_re,Complex.conj_im,
    mul_neg,sub_neg_eq_add] at he ho
  have hs : ((z^2+w^2).re)^2+((z^2+w^2).im)^2=0 := by
    calc
      _ = (z.re*z.re+z.im*z.im-(w.re*w.re+w.im*w.im))^2+
          4*(z.re*w.re+z.im*w.im)^2 := by
            simp only [pow_two,Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im]
            ring
      _ = 0 := by
        rw [he,show z.re*w.re+z.im*w.im=0 by nlinarith [ho]]
        ring
  apply Complex.ext
  · simp only [Complex.zero_re]
    nlinarith [sq_nonneg ((z^2+w^2).im)]
  · simp only [Complex.zero_im]
    nlinarith [sq_nonneg ((z^2+w^2).re)]
/-- The literal Beltrami metric trace on a real orthogonal equal-length pair. -/
theorem distortion_pair (mu z w : ℂ)
    (he : inner ℝ z z = inner ℝ w w) (ho : inner ℝ z w = 0) :
    inner ℝ (z+mu*conj z) (z+mu*conj z)+
      inner ℝ (w+mu*conj w) (w+mu*conj w) =
      (1+‖mu‖^2)*(inner ℝ z z+inner ℝ w w) := by
  have h := orthogonal_squares z w he ho
  have hr := congrArg Complex.re h
  have hi := congrArg Complex.im h
  simp only [pow_two,Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,
    Complex.zero_re,Complex.zero_im] at hr hi
  simp only [Complex.inner,Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,
    Complex.conj_re,Complex.conj_im,← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  linear_combination 2*mu.re*hr+2*mu.im*hi
end Bolza.LocalMaximalityConformalAlgebra
run_cmd do
  for name in [``Bolza.LocalMaximalityConformalAlgebra.orthogonal_squares,
      ``Bolza.LocalMaximalityConformalAlgebra.distortion_pair] do
    let info ← Lean.getConstInfo name
    if info.type.hasSorry then Lean.throwError m!"{name}: recovery in theorem type"
    match info with
    | .thmInfo thm => if thm.value.hasSorry then Lean.throwError m!"{name}: recovery in proof"
    | _ => Lean.throwError m!"{name}: expected theorem"
