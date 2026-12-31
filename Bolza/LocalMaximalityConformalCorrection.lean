/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Trace
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
namespace Bolza.LocalMaximalityConformalCorrection
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
/-- Section argument first, direction argument second. -/
def correction (ell : E →L[ℝ] ℝ) (G : E) : E →L[ℝ] E →L[ℝ] E :=
  let L : E →L[ℝ] E →L[ℝ] ℝ :=
    { toFun := fun Y => innerSL ℝ Y
      map_add' := by intro Y Z; ext X; simp [inner_add_left]
      map_smul' := by intro r Y; ext X; simp [real_inner_smul_left]
      cont := (innerSL ℝ).continuous }
  ContinuousLinearMap.smulRightL ℝ ℝ ℝ E E ell +
    ell.smulRight (ContinuousLinearMap.id ℝ E) -
      ((ContinuousLinearMap.smulRightL ℝ ℝ ℝ E E).flip G).comp L
theorem correction_apply (ell : E →L[ℝ] ℝ) (G Y X : E) :
    correction ell G Y X=ell X • Y+ell Y • X-inner ℝ Y X • G := by
  simp [correction]
theorem correction_symmetric (ell : E →L[ℝ] ℝ) (G X Y : E) :
    correction ell G Y X=correction ell G X Y := by
  rw [correction_apply,correction_apply,real_inner_comm X Y]
  abel
theorem correction_pair (ell : E →L[ℝ] ℝ) (G : E)
    (hG : ∀ U,inner ℝ G U=ell U) (X Y Z : E) :
    inner ℝ (correction ell G Y X) Z+inner ℝ Y (correction ell G Z X)=
      2*ell X*inner ℝ Y Z := by
  simp only [correction_apply,inner_sub_left,inner_add_left,real_inner_smul_left,
    inner_sub_right,inner_add_right,real_inner_smul_right,hG]
  rw [real_inner_comm G Y,hG,real_inner_comm X Z]
  ring
theorem correction_trace [FiniteDimensional ℝ E] (ell : E →L[ℝ] ℝ) (G : E)
    (hG : ∀ U,inner ℝ G U=ell U) (Y : E) :
    LinearMap.trace ℝ E (correction ell G Y).toLinearMap=
      (Module.finrank ℝ E : ℝ)*ell Y := by
  have he : (correction ell G Y).toLinearMap=
      ell.toLinearMap.smulRight Y+ell Y • LinearMap.id-
        (innerSL ℝ Y).toLinearMap.smulRight G := by
    ext X
    simp [correction_apply]
  rw [he,map_sub,map_add,map_smul,LinearMap.trace_smulRight,
    LinearMap.trace_smulRight,LinearMap.trace_id]
  simp only [ContinuousLinearMap.coe_coe,innerSL_apply_apply,smul_eq_mul]
  rw [real_inner_comm G Y,hG]
  ring
end Bolza.LocalMaximalityConformalCorrection
run_cmd do
  for n in [``Bolza.LocalMaximalityConformalCorrection.correction,
      ``Bolza.LocalMaximalityConformalCorrection.correction_apply,
      ``Bolza.LocalMaximalityConformalCorrection.correction_symmetric,
      ``Bolza.LocalMaximalityConformalCorrection.correction_pair,
      ``Bolza.LocalMaximalityConformalCorrection.correction_trace] do
    let i ← Lean.getConstInfo n
    if i.type.hasSorry then Lean.throwError m!"{n}: recovery in type"
    if let some e := i.value? then
      if e.hasSorry then Lean.throwError m!"{n}: recovery in body"
