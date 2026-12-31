/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.IntegratedChart.CalibrationJoin
import Bolza.PaperSkeleton.ThetaChart.MarkingReplacement

/-! The integrated chart in plane form: a lift with distortion integral below `.09` has the target of a harmonic field with WP norm below `.30`. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Bolza.PaperSkeleton.IntegratedChart.LiftChart

open MeasureTheory Complex Topology Set Model
open CalibrationSum (distortion)
open CalibrationJoin (Domain exists_field)
open UpperHalfPlane hiding I
open ThetaChart ThetaChart.SmallSchwarzian ThetaChart.SchwarzianCoordinate
open MarkingReplacement (Fibres exists_coverMarking_of_solutions)
open NativeMarkedReadout (CoverMarking)
open ProjectiveDeckCovariance (coeff coeff_invariant)
open WPNativeBeltramiDifferential
open WPNativeQuadraticPullback (upperExpression)
open WPNativeReflectedBanach WPNativeReflectedDeckAction
open scoped UpperHalfPlane

attribute [local instance] lowerTopology reflectedComplete
attribute [local instance] WPNativeBeltramiComplex.fieldAddCommGroup
attribute [local instance] WPNativeBeltramiComplex.complexModule

/-- The Beltrami equation of a lift, where the determinant is positive. -/
theorem coeff_equation {U : ℍ ≃ₜ ℍ} {z : ℂ} (hz : 0 < z.im) (h : 0 < realDet (fderiv ℝ (upperExpression U) z)) :
    antiPart (fderiv ℝ (upperExpression U) z) = coeff U z * linearPart (fderiv ℝ (upperExpression U) z) := by
  have h0 : linearPart (fderiv ℝ (upperExpression U) z) ≠ 0 := by
    intro e
    rw [determinant, e, normSq_zero] at h
    linarith [normSq_nonneg (antiPart (fderiv ℝ (upperExpression U) z))]
  rw [coeff, ite_eq_left hz, div_mul_cancel₀ _ h0]

/-- The coefficient of a lift is measurable. -/
theorem measurable_coeff (U : ℍ ≃ₜ ℍ) : Measurable (coeff U) := by
  have hUpper : MeasurableSet {z : ℂ | (0 : ℝ) < z.im} :=
    measurableSet_lt measurable_const Complex.continuous_im.measurable
  exact Measurable.ite hUpper (PositiveLiftAE.measurable_coefficient U) measurable_const

/-- A map with positive determinant of `fderiv` is differentiable there. -/
theorem differentiableAt_of_det {F : ℂ → ℂ} {z : ℂ} (h : 0 < realDet (fderiv ℝ F z)) : DifferentiableAt ℝ F z := by
  by_contra e
  rw [fderiv_zero_of_not_differentiableAt e, determinant] at h
  simp [linearPart, antiPart] at h

private theorem invariant_of_lift {X Y : Surface} {U : ℍ ≃ₜ ℍ}
    (hU : Fibres X Y U)
    (hd : ∀ᵐ z : ℂ, 0 < z.im → DifferentiableAt ℝ (upperExpression U) z) :
    Invariant X.group (coeff U) := by
  intro g p q r s h hγ
  obtain ⟨δ, hδ⟩ := MarkingReplacement.exists_deck Y U g fun z =>
    (hU _ _).mpr ((Straightening.Simplicity.projection_eq_iff_deck X _ _).mpr ⟨g, rfl⟩)
  obtain ⟨p', q', r', s', h', hδ'⟩ := MarkingReplacement.exists_real Y δ
  filter_upwards [hd] with z hz
  exact coeff_invariant hδ h h' hγ hδ' hz

/-- **The endpoint in the vocabulary of `LowerAgreement`.** `U` is a lift of a homeomorphism from the Bolza surface to `Y`, with positive determinant and
Beltrami coefficient at most `k < 1` almost everywhere. If its distortion integral over `F` is below `.09`, there is a harmonic field `v` with `‖v‖ < .30`
and `‖v‖²` at most the integral. Each normalized solution for `coeff U` agrees below with a solution for the cover coefficient of `v`. -/
theorem exists_agreement (B : Reference.BolzaWitness) [MulAction B.geometry.group ℍ] {F : Set ℍ} (D : Domain B.geometry.group F) :
    letI := WPNativeBolzaEvaluation.normedGroup B.systoleInput B.geometry
    letI := WPNativeBolzaEvaluation.normedSpace B.systoleInput B.geometry
    ∀ (hV : Module.finrank ℂ (WPNativeBeltramiComplex.fields B.geometry.rho) = 3)
    (J : WPNativeBeltramiComplex.fields B.geometry.rho ≃L[ℂ] reflectedSpace B.geometry.group) {a : ℝ} (ha : a ^ 2 ≤ 0.298793) (hJ : ∀ v, 2 * ‖J v‖ ≤ a * ‖v‖)
    (cover : ∀ v (z : ℍ), QCNativeCoefficient.coverCoefficient B.geometry B.systoleInput v z = -2 * (J v).val (mirrorLower z))
    (norm : ∀ v, ‖v‖ ^ 2 = ∫ z : ℍ in F, ‖coef (J v).val z‖ ^ 2)
    {Y : GenusTwo} {U : ℍ ≃ₜ ℍ} (hU : Fibres (Reference.surface B) Y.val U) (hp : ∀ᵐ z : ℂ, 0 < z.im → 0 < realDet (fderiv ℝ (upperExpression U) z))
    {k : ℝ} (hk0 : 0 < k) (hk : k < 1) (hb : ∀ᵐ z : ℂ, ‖coeff U z‖ ≤ k) (hE : ∫ z in F, distortion (coeff U) z < 0.09),
    ∃ v : WPNativeBeltramiComplex.fields B.geometry.rho, ‖v‖ < 0.30 ∧ ‖v‖ ^ 2 ≤ ∫ z in F, distortion (coeff U) z ∧
      ∀ source : ℂ → ℂ, Normal (coeff U) source → ∃ (g : ℂ → ℂ) (b : RiemannDynamics.BeltramiCoeff), RiemannDynamics.IsQCAnalytic g b ∧ EqOn source g {z | z.im < 0} ∧
        ∀ᵐ z : ℂ, 0 < z.im → b.μ z = WPNativeUpperPlanarLInfinity.zeroExtend (QCNativeCoefficient.coverCoefficient B.geometry B.systoleInput v) z := by
  letI := WPNativeBolzaEvaluation.normedGroup B.systoleInput B.geometry
  letI := WPNativeBolzaEvaluation.normedSpace B.systoleInput B.geometry
  intro hV J a ha hJ cover norm Y U hU hp k hk0 hk hb hE
  have hd : ∀ᵐ z : ℂ, 0 < z.im → DifferentiableAt ℝ (upperExpression U) z := hp.mono fun z h hz => differentiableAt_of_det (h hz)
  have h0 : ∀ᵐ z : ℂ, z.im ≤ 0 → coeff U z = 0 := .of_forall fun z hz => ite_eq_right (not_lt.mpr hz)
  obtain ⟨v, v1, v2, agree⟩ := exists_field B D hV J ha hJ norm (measurable_coeff U) hk0 hk hb h0 (invariant_of_lift hU hd) hE
  obtain ⟨f, hf⟩ := exists_solves (Q := (J v).val) (((hJ v).trans (scalar ha (norm_nonneg v) v1.le)).trans_lt (by norm_num))
  refine ⟨v, v1, v2, fun source hs => ?_⟩
  have e := agree f source hf hs
  obtain ⟨bf, hbf, qf, -⟩ := hf
  refine ⟨f, bf, qf, fun z hz => (e hz).symm, .of_forall fun z hz => ?_⟩
  have e1 : WPNativeUpperPlanarLInfinity.zeroExtend (QCNativeCoefficient.coverCoefficient B.geometry B.systoleInput v) ((⟨z, hz⟩ : ℍ) : ℂ)
      = QCNativeCoefficient.coverCoefficient B.geometry B.systoleInput v ⟨z, hz⟩ := UpperHalfPlane.coe_injective.extend_apply _ _ _
  exact (hbf z).trans ((coef_upper _ ⟨z, hz⟩).trans ((cover v ⟨z, hz⟩).symm.trans e1.symm))

/-- **The integrated chart.** If `U` is also locally Lipschitz, `Y` has a marking by a harmonic field `v` with `‖v‖ < .30`, and `‖v‖²` is at most the
distortion integral. The premise `marking` is the realization of each small harmonic field. -/
theorem exists_coverMarking (B : Reference.BolzaWitness) [MulAction B.geometry.group ℍ] {F : Set ℍ} (D : Domain B.geometry.group F) :
    letI := WPNativeBolzaEvaluation.normedGroup B.systoleInput B.geometry
    letI := WPNativeBolzaEvaluation.normedSpace B.systoleInput B.geometry
    ∀ (hV : Module.finrank ℂ (WPNativeBeltramiComplex.fields B.geometry.rho) = 3)
    (J : WPNativeBeltramiComplex.fields B.geometry.rho ≃L[ℂ] reflectedSpace B.geometry.group) {a : ℝ} (ha : a ^ 2 ≤ 0.298793) (hJ : ∀ v, 2 * ‖J v‖ ≤ a * ‖v‖)
    (cover : ∀ v (z : ℍ), QCNativeCoefficient.coverCoefficient B.geometry B.systoleInput v z = -2 * (J v).val (mirrorLower z))
    (norm : ∀ v, ‖v‖ ^ 2 = ∫ z : ℍ in F, ‖coef (J v).val z‖ ^ 2)
    (marking : ∀ v : WPNativeBeltramiComplex.fields B.geometry.rho, ‖v‖ < 0.30 → ∃ (X : GenusTwo) (U₀ : ℍ ≃ₜ ℍ), CoverMarking B v X U₀)
    {Y : GenusTwo} {U : ℍ ≃ₜ ℍ} (hU : Fibres (Reference.surface B) Y.val U) (hLip : ∀ z : ℍ, ∃ C, ∃ s ∈ 𝓝 (z : ℂ), LipschitzOnWith C (upperExpression U) s)
    (hp : ∀ᵐ z : ℂ, 0 < z.im → 0 < realDet (fderiv ℝ (upperExpression U) z))
    {k : ℝ} (hk0 : 0 < k) (hk : k < 1) (hb : ∀ᵐ z : ℂ, ‖coeff U z‖ ≤ k) (hE : ∫ z in F, distortion (coeff U) z < 0.09),
    ∃ (v : WPNativeBeltramiComplex.fields B.geometry.rho) (W : ℍ ≃ₜ ℍ), ‖v‖ < 0.30 ∧ ‖v‖ ^ 2 ≤ ∫ z in F, distortion (coeff U) z ∧ CoverMarking B v Y W := by
  letI := WPNativeBolzaEvaluation.normedGroup B.systoleInput B.geometry
  letI := WPNativeBolzaEvaluation.normedSpace B.systoleInput B.geometry
  intro hV J a ha hJ cover norm marking Y U hU hLip hp k hk0 hk hb hE
  obtain ⟨v, v1, v2, agree⟩ := exists_agreement B D hV J ha hJ cover norm hU hp hk0 hk hb hE
  obtain ⟨source, hs⟩ := exists_normal (measurable_coeff U) hk hb
  obtain ⟨g, b, qg, e, hg⟩ := agree source hs
  obtain ⟨bs, hbs, qs, -⟩ := hs
  obtain ⟨X, U₀, hX⟩ := marking v v1
  obtain ⟨W, hW⟩ := exists_coverMarking_of_solutions B hX hU hLip qs qg (by
    filter_upwards [hbs, hp] with z h1 h2 hz
    rw [h1]; exact coeff_equation hz (h2 hz)) hg e
  exact ⟨v, W, v1, v2, hW⟩

end Bolza.PaperSkeleton.IntegratedChart.LiftChart

#print axioms Bolza.PaperSkeleton.IntegratedChart.LiftChart.coeff_equation
#print axioms Bolza.PaperSkeleton.IntegratedChart.LiftChart.measurable_coeff
#print axioms Bolza.PaperSkeleton.IntegratedChart.LiftChart.differentiableAt_of_det
#print axioms Bolza.PaperSkeleton.IntegratedChart.LiftChart.exists_agreement
#print axioms Bolza.PaperSkeleton.IntegratedChart.LiftChart.exists_coverMarking
