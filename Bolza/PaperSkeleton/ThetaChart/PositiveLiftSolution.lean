/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.ThetaChart.PositiveLiftAE
import Bolza.PaperSkeleton.ThetaChart.ProjectiveDeckCovariance
import Bolza.PaperSkeleton.ThetaChart.QCLocalWeyl
import RiemannDynamics.QC.MRMT.Uniqueness

/-! The normalized plane solution for the coefficient of a positive lift. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.ThetaChart.PositiveLiftSolution

open MeasureTheory Model RiemannDynamics Set
open PositiveBall (PositiveLift)
open PositiveLiftAE (ae_beltrami_of_positiveLift coefficient measurable_coefficient)
open ThetaFamily.Dumbbell.DistortionMetric (IntrinsicBilipschitz)
open WPNativeBeltramiDifferential (antiPart linearPart)
open WPNativeQuadraticPullback (upperExpression)
open scoped ComplexConjugate ENNReal UpperHalfPlane

/-- Extend the coefficient of the upper lift by zero outside the upper half-plane. -/
def planeCoefficient (U : ℍ ≃ₜ ℍ) (z : ℂ) : ℂ :=
  if 0 < z.im then coefficient U z else 0

private theorem measurable_planeCoefficient (U : ℍ ≃ₜ ℍ) : Measurable (planeCoefficient U) :=
  Measurable.ite (measurableSet_lt measurable_const Complex.continuous_im.measurable)
    (measurable_coefficient U) measurable_const

private def boundedPlaneCoefficient (U : ℍ ≃ₜ ℍ) (t : ℝ) (z : ℂ) : ℂ :=
  if ‖planeCoefficient U z‖ ≤ t then planeCoefficient U z else 0

private theorem boundedPlaneCoefficient_norm (U : ℍ ≃ₜ ℍ) {t : ℝ} (ht : 0 ≤ t) (z : ℂ) :
    ‖boundedPlaneCoefficient U t z‖ ≤ t := by
  by_cases hz : ‖planeCoefficient U z‖ ≤ t
  · simpa only [boundedPlaneCoefficient, if_pos hz] using hz
  · simpa only [boundedPlaneCoefficient, if_neg hz, norm_zero] using ht

theorem ae_norm_le {X Y : Surface} {k : ℝ} (hk : 1 ≤ k)
    {f : X.carrier ≃ₜ Y.carrier} (hf : IntrinsicBilipschitz (X := X) (Y := Y) k f)
    {U : ℍ ≃ₜ ℍ} (hU : PositiveLift k f U) :
    ∀ᵐ z ∂(volume : Measure ℂ), ‖planeCoefficient U z‖ ≤ (k ^ 2 - 1) / (k ^ 2 + 1) := by
  filter_upwards [ae_beltrami_of_positiveLift hk hf hU] with z hz
  by_cases hIm : 0 < z.im
  · rw [planeCoefficient, if_pos hIm]
    exact (hz hIm).2.2.2
  · rw [planeCoefficient, if_neg hIm, norm_zero]
    exact div_nonneg (sub_nonneg.mpr (one_le_pow₀ hk)) (by positivity)

/-- The plane coefficient has a pointwise bounded representative for the
normalized solution and the affine solution family. -/
def beltramiCoeff {X Y : Surface} {k : ℝ} (hk : 1 ≤ k)
    {f : X.carrier ≃ₜ Y.carrier} (hf : IntrinsicBilipschitz (X := X) (Y := Y) k f)
    {U : ℍ ≃ₜ ℍ} (hU : PositiveLift k f U) : BeltramiCoeff where
  μ := boundedPlaneCoefficient U ((k ^ 2 - 1) / (k ^ 2 + 1))
  measurable := Measurable.ite
    (measurableSet_le (measurable_planeCoefficient U).norm measurable_const)
    (measurable_planeCoefficient U) measurable_const
  bound := by
    have ht : 0 ≤ (k ^ 2 - 1) / (k ^ 2 + 1) :=
      div_nonneg (sub_nonneg.mpr (one_le_pow₀ hk)) (by positivity)
    have hk' : (k ^ 2 - 1) / (k ^ 2 + 1) < 1 := by
      apply (div_lt_iff₀ (show 0 < k ^ 2 + 1 by positivity)).2
      linarith
    exact (eLpNormEssSup_le_of_ae_bound (Filter.Eventually.of_forall
      (boundedPlaneCoefficient_norm U ht))).trans_lt
      (ENNReal.ofReal_lt_one.mpr hk')

theorem beltramiCoeff_norm_le {X Y : Surface} {k : ℝ} (hk : 1 ≤ k)
    {f : X.carrier ≃ₜ Y.carrier} (hf : IntrinsicBilipschitz (X := X) (Y := Y) k f)
    {U : ℍ ≃ₜ ℍ} (hU : PositiveLift k f U) (z : ℂ) :
    ‖(beltramiCoeff hk hf hU).μ z‖ ≤ (k ^ 2 - 1) / (k ^ 2 + 1) :=
  boundedPlaneCoefficient_norm U (div_nonneg (sub_nonneg.mpr (one_le_pow₀ hk)) (by positivity)) z

theorem beltramiCoeff_eq_zero_below {X Y : Surface} {k : ℝ} (hk : 1 ≤ k)
    {f : X.carrier ≃ₜ Y.carrier} (hf : IntrinsicBilipschitz (X := X) (Y := Y) k f)
    {U : ℍ ≃ₜ ℍ} (hU : PositiveLift k f U) (z : ℂ) (hz : z.im ≤ 0) :
    (beltramiCoeff hk hf hU).μ z = 0 := by
  simp [beltramiCoeff, boundedPlaneCoefficient, planeCoefficient, not_lt.mpr hz]

/-- The bounded coefficient used by normalized MRMT has the deck covariance
of the original lift. -/
theorem beltramiCoeff_deck_covariant {X Y : Surface} {k : ℝ} (hk : 1 ≤ k)
    {f : X.carrier ≃ₜ Y.carrier} (hf : IntrinsicBilipschitz (X := X) (Y := Y) k f)
    {U : ℍ ≃ₜ ℍ} (hU : PositiveLift k f U) {γ δ : ℍ ≃ᵢ ℍ}
    (hConj : ∀ z, δ (U z) = U (γ z)) {a b c d a' b' c' d' : ℝ}
    (h : a * d - b * c = 1) (h' : a' * d' - b' * c' = 1)
    (hγ : ∀ z : ℍ, ((γ z : ℍ) : ℂ) = BoundaryAgreement.real a b c d z)
    (hδ : ∀ z : ℍ, ((δ z : ℍ) : ℂ) = BoundaryAgreement.real a' b' c' d' z) :
    let μ := (beltramiCoeff hk hf hU).μ
    ∀ᵐ z ∂(volume : Measure ℂ),
      μ (BoundaryAgreement.real a b c d z) * ((c : ℂ) * z + d) ^ 2 =
        μ z * conj ((c : ℂ) * z + d) ^ 2 := by
  filter_upwards [ae_beltrami_of_positiveLift hk hf hU] with z hz
  have hCov := ProjectiveDeckCovariance.coeff_invariant hConj h h' hγ hδ
    (fun him => (hz him).1.differentiableAt)
  exact ProjectiveDeckCovariance.clip_covariant hCov ((k ^ 2 - 1) / (k ^ 2 + 1))

/-- The normalized solution uses the actual lift coefficient in the upper
half-plane and is holomorphic in the lower half-plane. -/
theorem exists_normalized_solution {X Y : Surface} {k : ℝ} (hk : 1 ≤ k)
    {f : X.carrier ≃ₜ Y.carrier} (hf : IntrinsicBilipschitz (X := X) (Y := Y) k f)
    {U : ℍ ≃ₜ ℍ} (hU : PositiveLift k f U) :
    let b := beltramiCoeff hk hf hU
    ∃ F : ℂ → ℂ, IsQCAnalytic F b ∧ F 0 = 0 ∧ F 1 = 1 ∧
      (∀ᵐ z ∂(volume : Measure ℂ), 0 < z.im →
        let D := fderiv ℝ (upperExpression U) z
        antiPart D = b.μ z * linearPart D) ∧
      DifferentiableOn ℂ F {z : ℂ | z.im < 0} := by
  obtain ⟨F, ⟨hF, h₀, h₁⟩, _⟩ := mrmt_unique_normalized (beltramiCoeff hk hf hU)
  refine ⟨F, hF, h₀, h₁, ?_, ?_⟩
  · filter_upwards [ae_beltrami_of_positiveLift hk hf hU] with z hz hIm
    have hBound := (hz hIm).2.2.2
    simpa only [beltramiCoeff, boundedPlaneCoefficient, planeCoefficient, if_pos hIm, if_pos hBound]
      using (hz hIm).2.2.1
  · refine QCLocalWeyl.differentiableOn_of_coefficient_zero hF (isOpen_lt Complex.continuous_im continuous_const) ?_
    apply Filter.Eventually.of_forall
    intro z hz
    exact beltramiCoeff_eq_zero_below hk hf hU z (show z.im < 0 from hz).le

end Bolza.PaperSkeleton.ThetaChart.PositiveLiftSolution

#print axioms Bolza.PaperSkeleton.ThetaChart.PositiveLiftSolution.ae_norm_le
#print axioms Bolza.PaperSkeleton.ThetaChart.PositiveLiftSolution.beltramiCoeff_norm_le
#print axioms Bolza.PaperSkeleton.ThetaChart.PositiveLiftSolution.beltramiCoeff_eq_zero_below
#print axioms Bolza.PaperSkeleton.ThetaChart.PositiveLiftSolution.beltramiCoeff_deck_covariant
#print axioms Bolza.PaperSkeleton.ThetaChart.PositiveLiftSolution.exists_normalized_solution
