/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartTriangleSquareArea
public import Mathlib.MeasureTheory.Integral.DivergenceTheorem

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Bolza.ThinPartTriangleStokes
open Topology Set MeasureTheory
open scoped UpperHalfPlane ENNReal Matrix
open ThinPartFermi (Plane)
open ThinPartNativeHalfspaces ThinPartTriangleSquare ThinPartTriangleSquareArea

/-- Literal horizontal partials of the actual square map. -/
def numeratorA (x p q : ℍ) (t : Plane) : ℝ :=
  (1-t.2)*((coordinates p).1-(coordinates x).1)+t.2*((coordinates q).1-(coordinates x).1)
def numeratorB (x p q : ℍ) (t : Plane) : ℝ :=
  t.1*((coordinates q).1-(coordinates p).1)

/-- The two coefficients of the actual pullback of dx/y. -/
def coefficientA (x p q : ℍ) (t : Plane) : ℝ := numeratorA x p q t/(realMap x p q t).2
def coefficientB (x p q : ℍ) (t : Plane) : ℝ := numeratorB x p q t/(realMap x p q t).2

/-- Full coefficient derivative, expressed using the already derived original-coordinate matrix. -/
def differentialA (x p q : ℍ) (t : Plane) : Plane →L[ℝ] ℝ :=
  ((1/(realMap x p q t).2)*((coordinates q).1-(coordinates p).1)) • ContinuousLinearMap.snd ℝ ℝ ℝ -
    (numeratorA x p q t/(realMap x p q t).2^2) •
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (realDifferential x p q t))
def differentialB (x p q : ℍ) (t : Plane) : Plane →L[ℝ] ℝ :=
  ((1/(realMap x p q t).2)*((coordinates q).1-(coordinates p).1)) • ContinuousLinearMap.fst ℝ ℝ ℝ -
    (numeratorB x p q t/(realMap x p q t).2^2) •
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (realDifferential x p q t))

theorem coefficientA_hasFDerivAt (x p q : ℍ) (t : Plane) (ht : t∈square) :
    HasFDerivAt (coefficientA x p q) (differentialA x p q t) t := by
  have hs := hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := t)
  have hn := (((hasFDerivAt_const (1:ℝ) t).sub hs).mul_const
    ((coordinates p).1-(coordinates x).1)).add
      (hs.mul_const ((coordinates q).1-(coordinates x).1))
  have hh := hn.mul ((hasFDerivAt_inv (ne_of_gt (realMap_height x p q t ht))).comp t
    (realMap_hasFDerivAt x p q t ht).snd)
  convert hh using 1
  · funext u
    simp only [coefficientA,coefficientB,numeratorA,numeratorB,div_eq_mul_inv,Pi.mul_apply,Pi.add_apply,Pi.sub_apply,Function.comp_apply]
  · apply ContinuousLinearMap.ext
    intro v
    simp [differentialA,numeratorA,IsSubApply.sub_apply,
      IsAddApply.add_apply,IsSMulApply.smul_apply,smul_eq_mul]
    field_simp [ne_of_gt (realMap_height x p q t ht)] <;> ring

theorem coefficientB_hasFDerivAt (x p q : ℍ) (t : Plane) (ht : t∈square) :
    HasFDerivAt (coefficientB x p q) (differentialB x p q t) t := by
  have hr := hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := t)
  have hn := hr.mul_const ((coordinates q).1-(coordinates p).1)
  have hh := hn.mul ((hasFDerivAt_inv (ne_of_gt (realMap_height x p q t ht))).comp t
    (realMap_hasFDerivAt x p q t ht).snd)
  convert hh using 1
  · funext u
    simp only [coefficientA,coefficientB,numeratorA,numeratorB,div_eq_mul_inv,Pi.mul_apply,Pi.add_apply,Pi.sub_apply,Function.comp_apply]
  · apply ContinuousLinearMap.ext
    intro v
    simp [differentialB,numeratorB,IsSubApply.sub_apply,
      IsAddApply.add_apply,IsSMulApply.smul_apply,smul_eq_mul]
    field_simp [ne_of_gt (realMap_height x p q t ht)] <;> ring

theorem coefficientA_continuousOn (x p q : ℍ) : ContinuousOn (coefficientA x p q) square := by
  intro t ht
  exact (coefficientA_hasFDerivAt x p q t ht).continuousAt.continuousWithinAt

theorem coefficientB_continuousOn (x p q : ℍ) : ContinuousOn (coefficientB x p q) square := by
  intro t ht
  exact (coefficientB_hasFDerivAt x p q t ht).continuousAt.continuousWithinAt

/-- The literal signed curl of the actual pullback equals the signed hyperbolic Jacobian density. -/
theorem curl (x p q : ℍ) (t : Plane) (ht : t∈square) :
    differentialB x p q t (1,0)-differentialA x p q t (0,1)=
      t.1*determinant x p q/(2*(realMap x p q t).2^3) := by
  have hy := ne_of_gt (realMap_height x p q t ht)
  simp only [differentialA,differentialB,IsSubApply.sub_apply,
    IsSMulApply.smul_apply,ContinuousLinearMap.comp_apply,
    smul_eq_mul]
  change _-(numeratorB x p q t/(realMap x p q t).2^2)*(realDifferential x p q t (1,0)).2 -
    (_-(numeratorA x p q t/(realMap x p q t).2^2)*(realDifferential x p q t (0,1)).2)=_
  rw [realDifferential_apply,realDifferential_apply]
  dsimp only
  simp only [realMatrix,Matrix.of_apply,Matrix.cons_val_zero,Matrix.cons_val_one]
  dsimp [numeratorA,numeratorB,chartMatrix,determinant]
  field_simp [hy]
  ring

/-- Counterclockwise square-boundary integral, with the collapsed edge retained explicitly. -/
def boundary (x p q : ℍ) : ℝ :=
  ((∫ r in (0:ℝ)..1,coefficientA x p q (r,0))-
    ∫ r in (0:ℝ)..1,coefficientA x p q (r,1))+
    (∫ s in (0:ℝ)..1,coefficientB x p q (1,s))-
    ∫ s in (0:ℝ)..1,coefficientB x p q (0,s)

/-- Actual square Stokes: no boundary or area identity is supplied as an assumption. -/
theorem square_stokes (x p q : ℍ) :
    (∫ t in square,t.1*determinant x p q/(2*(realMap x p q t).2^3))=boundary x p q := by
  have hi : IntegrableOn (fun t => differentialB x p q t (1,0)+(-differentialA x p q t) (0,1)) square := by
    have hc : ContinuousOn (fun t : Plane => t.1*determinant x p q/(2*(realMap x p q t).2^3)) square := by
      apply ContinuousOn.div
      · exact (continuous_fst.mul continuous_const).continuousOn
      · exact (continuous_const.mul ((realMap_continuous x p q).snd.pow 3)).continuousOn
      · intro t ht
        exact ne_of_gt (mul_pos (by norm_num : (0:ℝ)<2) (pow_pos (realMap_height x p q t ht) 3))
    apply (hc.congr ?_).integrableOn_compact square_compact
    intro t ht
    simpa only [IsNegApply.neg_apply,sub_eq_add_neg] using curl x p q t ht
  have hs := integral_divergence_prod_Icc_of_hasFDerivAt_of_le
    (coefficientB x p q) (fun t => -coefficientA x p q t)
    (differentialB x p q) (fun t => -differentialA x p q t)
    (0,0) (1,1) (by constructor <;> norm_num)
    (coefficientB_continuousOn x p q) (coefficientA_continuousOn x p q).neg
    (fun t ht => coefficientB_hasFDerivAt x p q t ⟨⟨ht.1.1.le,ht.2.1.le⟩,⟨ht.1.2.le,ht.2.2.le⟩⟩)
    (fun t ht => (coefficientA_hasFDerivAt x p q t ⟨⟨ht.1.1.le,ht.2.1.le⟩,⟨ht.1.2.le,ht.2.2.le⟩⟩).neg) hi
  calc
    _ = ∫ t in square,differentialB x p q t (1,0)+(-differentialA x p q t) (0,1) := by
      apply setIntegral_congr_fun measurableSet_Icc
      intro t ht
      simpa only [IsNegApply.neg_apply,sub_eq_add_neg] using (curl x p q t ht).symm
    _ = _ := by
      simp only [intervalIntegral.integral_neg] at hs
      dsimp only [square]
      rw [hs]
      dsimp [boundary]
      ring

/-- The original actual triangle area equals its actual pullback boundary integral in positive orientation. -/
theorem triangle_stokes_positive (x p q : ℍ) (hd : 0<determinant x p q) :
    ((volume : Measure ℍ) (ThinPartFanTriangles.triangle x p q)).toReal=boundary x p q := by
  rw [triangle_area_integral_positive x p q hd,square_stokes]

end Bolza.ThinPartTriangleStokes
