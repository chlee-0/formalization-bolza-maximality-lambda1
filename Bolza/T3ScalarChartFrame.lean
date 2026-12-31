/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.LocalConformalFrame
public import Bolza.T3ChamberDifferential

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Bolza.T3ScalarChartFrame
open Complex Topology
open scoped ContDiff Manifold
open GluedCurve CurveAtlas
local notation "Ic" => 𝓘(ℝ,ℂ)
local notation "IR" => 𝓘(ℝ,ℝ)

variable (f : Space → ℝ) (i : Bool) (k : Kind) (p : Space)
    (hp : p∈(chart i k).source)

/-- The actual manifold derivative with its scalar codomain made explicit. -/
def differential (q : Space) : TangentSpace Ic q →L[ℝ] ℝ := mfderiv Ic IR f q

/-- Actual chart pullback of an arbitrary scalar function, not only invariant trials. -/
def chartFunction : ℂ → ℝ := fun z => f ((chart i k).symm z)
def coordinateCoefficient : ℂ :=
  ((fderiv ℝ (chartFunction f i k) (chart i k p) 1 : ℂ)-
    I*(fderiv ℝ (chartFunction f i k) (chart i k p) I : ℂ))/2
def coefficient (rho : ℝ) : ℂ :=
  let D := differential f p
  ((D (LocalConformalFrame.frame i k p hp rho 0) : ℂ)-
    I*(D (LocalConformalFrame.frame i k p hp rho 1) : ℂ))/2

theorem differential_coordinates (hf : MDifferentiable Ic IR f) (v : ℂ) :
    differential f p ((LocalConformalFrame.coordinates i k p hp).symm v)=
      fderiv ℝ (chartFunction f i k) (chart i k p) v := by
  have he := mdifferentiable_of_mem_atlas (I:=Ic) (chart_mem i k)
  have h := mfderiv_comp_apply_of_eq (chart i k p) (hf p)
    (he.mdifferentiableAt_symm ((chart i k).map_source hp)) ((chart i k).left_inv hp) v
  rw [mfderiv_eq_fderiv] at h
  change fderiv ℝ (chartFunction f i k) (chart i k p) v=
    differential f p ((LocalConformalFrame.coordinates i k p hp).symm v) at h
  exact h.symm

theorem differential_frame (hf : MDifferentiable Ic IR f) (rho : ℝ) (j : Fin 2) :
    differential f p (LocalConformalFrame.frame i k p hp rho j)=
      (1/Real.sqrt rho)*fderiv ℝ (chartFunction f i k) (chart i k p) (Complex.orthonormalBasisOneI j) := by
  rw [LocalConformalFrame.frame,differential_coordinates f i k p hp hf]
  simp only [map_smul,smul_eq_mul]

/-- The source's rho-squared is the metric coefficient rho in g=rho |dz|². -/
theorem coefficient_formula (hf : MDifferentiable Ic IR f) (rho : ℝ) :
    coefficient f i k p hp rho=coordinateCoefficient f i k p/(Real.sqrt rho : ℂ) := by
  simp only [coefficient,differential_frame f i k p hp hf,coordinateCoefficient,
    Complex.coe_orthonormalBasisOneI,Matrix.cons_val_zero,Matrix.cons_val_one,Complex.ofReal_mul]
  push_cast
  ring

/-- Construct the local gradient from the actual derivative. No gradient law
for the trial is supplied as a premise. -/
def gradient (rho : ℝ) : TangentSpace Ic p :=
  (LocalConformalFrame.coordinates i k p hp).symm
    ((1/rho : ℝ) • ((fderiv ℝ (chartFunction f i k) (chart i k p) 1 : ℂ)+
      I*(fderiv ℝ (chartFunction f i k) (chart i k p) I : ℂ)))

theorem gradient_pairing (hf : MDifferentiable Ic IR f) (rho : ℝ) (hr : 0<rho)
    (v : TangentSpace Ic p) :
    LocalConformalFrame.metric i k p hp rho (gradient f i k p hp rho) v=differential f p v := by
  have hd := differential_coordinates f i k p hp hf (LocalConformalFrame.coordinates i k p hp v)
  rw [(LocalConformalFrame.coordinates i k p hp).symm_apply_apply] at hd
  rw [hd,LocalConformalFrame.metric_apply,gradient,ContinuousLinearEquiv.apply_symm_apply,
    real_inner_smul_left]
  have hz : LocalConformalFrame.coordinates i k p hp v=
      (LocalConformalFrame.coordinates i k p hp v).re • (1 : ℂ)+
      (LocalConformalFrame.coordinates i k p hp v).im • I := by
    apply Complex.ext <;> simp [Complex.real_smul]
  conv_rhs => rw [hz,map_add,map_smul,map_smul]
  simp [Complex.inner,Complex.mul_re,Complex.mul_im,smul_eq_mul]
  field_simp [ne_of_gt hr]
  <;> ring

theorem mixed_gradient (h : Space → ℝ) (hf : MDifferentiable Ic IR f)
    (hh : MDifferentiable Ic IR h) (rho : ℝ) (hr : 0<rho) :
    LocalConformalFrame.metric i k p hp rho (gradient f i k p hp rho) (gradient h i k p hp rho)=
      4*(coefficient f i k p hp rho*star (coefficient h i k p hp rho)).re := by
  rw [coefficient_formula f i k p hp hf,coefficient_formula h i k p hp hh]
  have hs : Real.sqrt rho≠0 := (Real.sqrt_pos.mpr hr).ne'
  have hs2 := Real.sq_sqrt hr.le
  simp [LocalConformalFrame.metric_apply,gradient,coordinateCoefficient,real_inner_smul_left,
    real_inner_smul_right,Complex.inner,Complex.mul_re,Complex.mul_im,Complex.div_ofReal_re,
    Complex.div_ofReal_im,Complex.star_def]
  generalize ht : Real.sqrt rho=t at *
  rw [←hs2]
  field_simp [hs]
  <;> ring

/-- Real and complex models have the same two coordinate directional derivatives. -/
theorem plane_coefficient (F : ThinPartFermi.Plane → ℝ) (z : ℂ)
    (hF : DifferentiableAt ℝ F (ThinPartRealModel.coordinates z)) :
    ((fderiv ℝ (fun w => F (ThinPartRealModel.coordinates w)) z 1 : ℂ)-
      I*(fderiv ℝ (fun w => F (ThinPartRealModel.coordinates w)) z I : ℂ))/2=
      T3ChamberDifferential.dz F (ThinPartRealModel.coordinates z) := by
  have hd := hF.hasFDerivAt.comp z ThinPartRealModel.coordinates.hasFDerivAt
  change ((fderiv ℝ (F ∘ ThinPartRealModel.coordinates) z 1 : ℂ)-
    I*(fderiv ℝ (F ∘ ThinPartRealModel.coordinates) z I : ℂ))/2=_
  rw [hd.fderiv]
  rfl

end Bolza.T3ScalarChartFrame

run_cmd do
  for n in [
    ``Bolza.T3ScalarChartFrame.differential,
    ``Bolza.T3ScalarChartFrame.chartFunction,
    ``Bolza.T3ScalarChartFrame.coordinateCoefficient,
    ``Bolza.T3ScalarChartFrame.coefficient,
    ``Bolza.T3ScalarChartFrame.differential_coordinates,
    ``Bolza.T3ScalarChartFrame.differential_frame,
    ``Bolza.T3ScalarChartFrame.coefficient_formula,
    ``Bolza.T3ScalarChartFrame.gradient,
    ``Bolza.T3ScalarChartFrame.gradient_pairing,
    ``Bolza.T3ScalarChartFrame.mixed_gradient,
    ``Bolza.T3ScalarChartFrame.plane_coefficient] do
    let info ← Lean.getConstInfo n
    if info.type.hasSorry then Lean.throwError m!"{n}: recovery in TYPE"
    if let some value := info.value? then
      if value.hasSorry then Lean.throwError m!"{n}: recovery in VALUE"

#print Bolza.T3ScalarChartFrame.differential
#print axioms Bolza.T3ScalarChartFrame.differential
#print Bolza.T3ScalarChartFrame.chartFunction
#print axioms Bolza.T3ScalarChartFrame.chartFunction
#print Bolza.T3ScalarChartFrame.coordinateCoefficient
#print axioms Bolza.T3ScalarChartFrame.coordinateCoefficient
#print Bolza.T3ScalarChartFrame.coefficient
#print axioms Bolza.T3ScalarChartFrame.coefficient
#print Bolza.T3ScalarChartFrame.differential_coordinates
#print axioms Bolza.T3ScalarChartFrame.differential_coordinates
#print Bolza.T3ScalarChartFrame.differential_frame
#print axioms Bolza.T3ScalarChartFrame.differential_frame
#print Bolza.T3ScalarChartFrame.coefficient_formula
#print axioms Bolza.T3ScalarChartFrame.coefficient_formula
#print Bolza.T3ScalarChartFrame.gradient
#print axioms Bolza.T3ScalarChartFrame.gradient
#print Bolza.T3ScalarChartFrame.gradient_pairing
#print axioms Bolza.T3ScalarChartFrame.gradient_pairing
#print Bolza.T3ScalarChartFrame.mixed_gradient
#print axioms Bolza.T3ScalarChartFrame.mixed_gradient
#print Bolza.T3ScalarChartFrame.plane_coefficient
#print axioms Bolza.T3ScalarChartFrame.plane_coefficient
