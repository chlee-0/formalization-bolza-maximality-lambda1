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
set_option maxHeartbeats 500000
namespace Bolza.LocalMaximalityGaussianFrame
open scoped InnerProductSpace
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The pullback Gram determinant in a conformal, not normalized, real frame. -/
theorem gram (A : V ≃ₗ[ℝ] V) (e0 e1 : V) (R a b : ℝ)
    (h00 : inner ℝ e0 e0=R) (h01 : inner ℝ e0 e1=0) (h11 : inner ℝ e1 e1=R)
    (hA0 : A e0=(1+a) • e0+b • e1) (hA1 : A e1=b • e0+(1-a) • e1) :
    inner ℝ (A e0) (A e0)*inner ℝ (A e1) (A e1)-(inner ℝ (A e0) (A e1))^2=
      R^2*(1-(a^2+b^2))^2 := by
  have h10 : inner ℝ e1 e0=0 := by rw [real_inner_comm,h01]
  rw [hA0,hA1]
  simp only [inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,h00,h01,h10,h11]
  ring

/-- The actual conjugated curvature expression has this pullback numerator. -/
theorem numerator (A : V ≃ₗ[ℝ] V) (e0 e1 : V) (R a b : ℝ)
    (h00 : inner ℝ e0 e0=R) (h01 : inner ℝ e0 e1=0) (h11 : inner ℝ e1 e1=R)
    (hA0 : A e0=(1+a) • e0+b • e1) (hA1 : A e1=b • e0+(1-a) • e1) :
    inner ℝ (A (A.symm (inner ℝ e0 (A e1) • e1-inner ℝ e1 (A e1) • e0))) (A e0)=
      -R^2*(1-(a^2+b^2)) := by
  have h10 : inner ℝ e1 e0=0 := by rw [real_inner_comm,h01]
  rw [A.apply_symm_apply,hA0,hA1]
  simp only [inner_sub_left,inner_add_left,inner_add_right,real_inner_smul_left,
    real_inner_smul_right,h00,h01,h10,h11]
  ring

/-- Positive conformal scale and determinant give the literal Gaussian quotient. -/
theorem quotient (R d : ℝ) (hR : 0<R) (hd : 0<d) :
    0<R^2*d^2 ∧ (-R^2*d)/(R^2*d^2) = -1/d := by
  refine ⟨mul_pos (sq_pos_of_pos hR) (sq_pos_of_pos hd),?_⟩
  field_simp [hR.ne',hd.ne']
  <;> ring
end Bolza.LocalMaximalityGaussianFrame
run_cmd do
  for n in [``Bolza.LocalMaximalityGaussianFrame.gram,
      ``Bolza.LocalMaximalityGaussianFrame.numerator,
      ``Bolza.LocalMaximalityGaussianFrame.quotient] do
    let i ← Lean.getConstInfo n
    if i.type.hasSorry then Lean.throwError m!"{n}: recovery in type"
    if let some e := i.value? then
      if e.hasSorry then Lean.throwError m!"{n}: recovery in body"
