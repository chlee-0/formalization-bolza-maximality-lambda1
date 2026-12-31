/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.NativeMemberCoverBers
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The native member coefficient in the Ahlfors–Weill normalization. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.NativeMemberAhlforsWeill

open Complex GluedCurve WPNativeBolzaEvaluation
open scoped ComplexConjugate UpperHalfPlane

local notation "C" => MeasurableFrame.canonicalCover

/-- The reflected quadratic of the same member, on the lower half-plane. -/
def reflectedQuadratic (G : Geometry) (x y : Fin 3 → ℝ) : ℂ → ℂ :=
  WPNativeReflectedHarmonic.reflectedExpression G.rho G.compatible G.projection
    (T3QuadraticDictionary.field G (T3NativeWPUnits.normalizedDirection G x y))

set_option maxHeartbeats 2000000 in
/-- The coefficient of the comparison ODE is analytic on the lower half-plane. -/
theorem reflected_quadratic_analytic (G : Geometry) (x y : Fin 3 → ℝ) :
    AnalyticOnNhd ℂ (reflectedQuadratic G x y) {w : ℂ | w.im < 0} := by
  apply DifferentiableOn.analyticOnNhd _ (isOpen_lt Complex.continuous_im continuous_const)
  exact WPNativeReflectedHarmonic.actual_reflected_holomorphic G.projection G.localDiffeo
    C G.rho G.compatible G.positive G.metric G.assembled G.pullback G.signBase G.signPositive
    (T3QuadraticDictionary.field G (T3NativeWPUnits.normalizedDirection G x y))

set_option maxHeartbeats 2000000 in
/-- The preferred coefficient on the upper half-plane has the exact
Ahlfors–Weill sign and factor for the reflected quadratic. -/
theorem member_coefficient_eq (G : Geometry) (x y : Fin 3 → ℝ) (hSB : S_B) (z : ℍ) :
    NativeMemberCoverBers.memberCoefficient G x y hSB (z : ℂ) =
      (-2 : ℂ) * ((z.im ^ 2 : ℝ) : ℂ) * reflectedQuadratic G x y (conj (z : ℂ)) := by
  letI := normedGroup hSB G
  letI := normedSpace hSB G
  unfold NativeMemberCoverBers.memberCoefficient reflectedQuadratic
  rw [WPNativePlanarBeltramiRepresentatives.preferred_coe,
    WPNativeReflectedCoverCoefficient.nativeCoefficient_recovery,
    WPNativeReflectedHarmonic.reflected_at_upper]
  have hIm : ((z.im ^ 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 z.im_pos.ne')
  field_simp [hIm] <;> ring

end Bolza.NativeMemberAhlforsWeill

#print axioms Bolza.NativeMemberAhlforsWeill.reflected_quadratic_analytic
#print axioms Bolza.NativeMemberAhlforsWeill.member_coefficient_eq
