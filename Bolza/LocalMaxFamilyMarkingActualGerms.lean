/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.LocalMaxFamilyMarking
import Bolza.NativeMemberActualScale

set_option autoImplicit false

namespace Bolza.LocalMaxFamilyMarkingActualGerms

open WPNativeBolzaEvaluation NativeMemberCoverBersChart
open LocalMaxFamilyMarking WPNativeBeltramiDifferential
open WPNativeQuadraticPullback (upperExpression)
open scoped UpperHalfPlane

/-- The marking and the regularity theorem use the same plane extension. -/
theorem liftMap_eq_upperExpression (U : ℍ ≃ₜ ℍ) :
    liftMap U = upperExpression U := rfl

variable (G : Geometry) (x y : Fin 3 → ℝ) (hSB : S_B)
  (hs : T3NativeAnalyticInputsBoundEq.bound x y < 1)

/-- Every point of the open upper half-plane has a real analytic lift germ. -/
theorem selected_analytic :
    AnalyticOnNhd ℝ (liftMap (memberReparametrize G x y hSB hs))
      {z : ℂ | 0 < z.im} := by
  rw [liftMap_eq_upperExpression]
  intro z hz
  exact (NativeMemberActualRegularity.selected_reparametrization_germs G x y hSB hs
    (⟨z, hz⟩ : ℍ)).1

/-- The Beltrami equation and positive Jacobian hold pointwise for the
selected lift, by the forward and inverse germs and coefficient smallness. -/
theorem selected_beltrami (z : ℍ) :
    let L := fderiv ℝ (liftMap (memberReparametrize G x y hSB hs)) (z : ℂ)
    antiPart L = NativeMemberCoverBers.memberCoefficient G x y hSB (z : ℂ) * linearPart L ∧
      0 < realDet L := by
  dsimp only
  rw [liftMap_eq_upperExpression]
  let U := memberReparametrize G x y hSB hs
  let μ := NativeMemberCoverBers.memberCoefficient G x y hSB (z : ℂ)
  have h := NativeMemberActualRegularity.selected_reparametrization_germs G x y hSB hs
  have hEq : antiPart (fderiv ℝ (upperExpression U) (z : ℂ)) =
      μ * linearPart (fderiv ℝ (upperExpression U) (z : ℂ)) := (h z).2.2
  have hLinear := NativeMemberActualScale.linearPart_ne_zero U z μ
    (h z).1.differentiableAt (h (U z)).2.1.differentiableAt hEq
  exact ⟨hEq, determinant_pos _ μ hEq
    (NativeMemberDeckRecognition.member_coefficient_small G x y hSB hs (z : ℂ)) hLinear⟩

end Bolza.LocalMaxFamilyMarkingActualGerms
