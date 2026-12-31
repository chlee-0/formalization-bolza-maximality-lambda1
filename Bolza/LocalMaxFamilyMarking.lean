/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.NativeMemberCoverBers
public import Bolza.WPNativeBeltramiDifferential
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.LocalMaxFamilyMarking

open Set WPNativeBeltramiDifferential
open scoped ContDiff UpperHalfPlane

/-- The complex-valued coordinate map of the lift. Its equations below are
only asserted in the open upper half-plane. -/
def liftMap (U : ℍ ≃ₜ ℍ) (z : ℂ) : ℂ := (U (UpperHalfPlane.ofComplex z) : ℂ)

/-- The global lift of the identity marking for the prescribed harmonic
coefficient in the linear chart. NativeMemberComparisonChart
gives the analytic Beltrami equation and positive Jacobian locally.
NativeMemberCoverBers.ofTransportedCover gives a cover once the global
reparametrization and metric isometry are supplied. The missing step is to
obtain a single lift satisfying these equations for the same m everywhere. -/
structure MarkedBeltramiLift (G : WPNativeBolzaEvaluation.Geometry)
    {x y : Fin 3 → ℝ} {hSB : WPNativeBolzaEvaluation.S_B}
    {hsmall : T3NativeAnalyticInputsBoundEq.bound x y < 1}
    (m : NativeRegionTwoFamily.MemberCover G x y hSB hsmall) (U : ℍ ≃ₜ ℍ) : Prop where
  projection : ∀ z : ℍ, m.prh (U z) = G.projection z
  analytic : AnalyticOnNhd ℝ (liftMap U) {z : ℂ | 0 < z.im}
  beltrami : ∀ z : ℍ,
    let L := fderiv ℝ (liftMap U) (z : ℂ)
    antiPart L =
      NativeMemberCoverBers.memberCoefficient G x y hSB (z : ℂ) * linearPart L ∧
      0 < realDet L

/-- The analytic lift is absolutely continuous on every compact horizontal
or vertical segment in its domain. The statement allows any C¹
parametrization of such a segment. -/
theorem lift_acl (U : ℍ ≃ₜ ℍ)
    (h : AnalyticOnNhd ℝ (liftMap U) {z : ℂ | 0 < z.im})
    (line : ℝ → ℂ) (hline : ContDiff ℝ 1 line) {a b : ℝ}
    (hIn : MapsTo line (uIcc a b) {z : ℂ | 0 < z.im}) :
    AbsolutelyContinuousOnInterval (liftMap U ∘ line) a b := by
  have hf : ContDiffOn ℝ 1 (liftMap U) {z : ℂ | 0 < z.im} :=
    h.contDiffOn_of_completeSpace
  exact (hf.comp hline.contDiffOn hIn).absolutelyContinuousOnInterval

end Bolza.LocalMaxFamilyMarking
