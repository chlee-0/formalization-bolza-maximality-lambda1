/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.KYGlobal.SystoleRay
import Bolza.PaperSkeleton.SurfaceTheta.DoubleTrial.CenteredRayleigh
import Bolza.PaperSkeleton.BersDraft.CutTopologySideArea
import Bolza.PaperSkeleton.BersDraft.Hyperelliptic
import Bolza.LipschitzNativeH1.NativeEnergy
import Batteries.Tactic.OpenPrivate

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Bolza.PaperSkeleton.KYGlobal.SystoleEnergy

open MeasureTheory Filter Set Bundle
open Model
open BersDraft.Hyperelliptic (intrinsicEDist)
open LipschitzNativeH1.Projection LipschitzNativeH1.Admission
open private norm_measurable from Bolza.LipschitzNativeH1.NativeEnergy
open ThinPartFermi ThinPartEmbeddedCollar ThinPartAmbientCharts ThinPartAmbientDivergence
open ThinPartAmbientSmoothScalar (planarGradient)
open ThinPartWeightedDivergence (weightedArea)
open ThinBalancedCut.GradientDescent ThinBalancedCut.ChartTestAssembly
open ThinBalancedCut.ChartDistance (lift_lipschitzOn_ball)
open ThinBalancedCut.ChartWeakIdentity (ae_differentiableAt_of_ball_lipschitz)
open SurfaceTheta.DoubleTrial.Integrals.Quotient (centeredMass trialQuotient)
open scoped NNReal ENNReal UpperHalfPlane Manifold ContDiff Bundle InnerProductSpace

private theorem chart_bound (a : ℝ) {f : ℍ → ℝ} (hf : LipschitzWith 1 f) :
    ∀ᵐ p ∂ThinPartAmbientVolume.coordinateVolume,
      ThinPartCollarCylinder.metric 1 p.1
        (planarGradient ((SystoleRay.G a ∘ f) ∘ lift 1) p)
        (planarGradient ((SystoleRay.G a ∘ f) ∘ lift 1) p) ≤
      SystoleRay.H a (f (lift 1 p)) := by
  have hdiff : ∀ᵐ p ∂ThinPartAmbientVolume.coordinateVolume,
      DifferentiableAt ℝ (f ∘ lift 1) p := by
    rw [ThinPartAmbientChartTests.coordinateVolume_weighted, weightedArea]
    apply (withDensity_absolutelyContinuous _ _).ae_le
    apply ae_differentiableAt_of_ball_lipschitz
    intro r hr
    obtain ⟨C, hC⟩ := lift_lipschitzOn_ball r hr
    exact ⟨1 * C, hf.comp_lipschitzOnWith hC⟩
  filter_upwards [hdiff, LipschitzNativeH1.ChartEnergy.chart_energy_ae hf zero_lt_one] with p hp hunit
  let D := f ∘ lift 1
  let b := SystoleRay.dG a (D p)
  change ThinPartCollarCylinder.metric 1 p.1
    (planarGradient (SystoleRay.G a ∘ D) p) (planarGradient (SystoleRay.G a ∘ D) p) ≤
      SystoleRay.H a (D p)
  have hderiv := (SystoleRay.G_hasDerivAt a (D p)).comp_hasFDerivAt p hp.hasFDerivAt
  have hgrad : planarGradient (SystoleRay.G a ∘ D) p = b • planarGradient D p := by
    unfold planarGradient
    rw [hderiv.fderiv]
    apply Prod.ext
    · rfl
    · change b * fderiv ℝ D p (0, 1) / Real.cosh p.1 ^ 2 =
        b * (fderiv ℝ D p (0, 1) / Real.cosh p.1 ^ 2)
      rw [mul_div_assoc]
  rw [hgrad, ← SystoleRay.dG_sq]
  calc
    _ = b ^ 2 * ThinPartCollarCylinder.metric 1 p.1 (planarGradient D p) (planarGradient D p) := by
      simp only [ThinPartCollarCylinder.metric, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    _ ≤ b ^ 2 * 1 := mul_le_mul_of_nonneg_left (by simpa using hunit) (sq_nonneg b)
    _ = _ := mul_one _

local notation "P" => 𝓘(ℝ, Plane)

set_option maxHeartbeats 1600000 in
private theorem ambient_gradient_sq_le (X : Surface) (a : ℝ) (d : X.carrier → ℝ)
    (hd : letI := intrinsicPseudoMetric X; LipschitzWith 1 d) :
    letI := chartedSpace X.group X.disjoint
    letI := analytic_manifold X.group X.disjoint (ThinPartIsometryAnalytic.groups_analytic X.group)
    letI : RiemannianBundle (fun q : Ambient X.group => TangentSpace P q) :=
      ThinPartAmbientMetric.bundle X.group X.disjoint (ThinPartIsometryAnalytic.groups_analytic X.group)
    ∀ᵐ q ∂ThinPartAmbientVolume.metricVolume X.group X.disjoint,
      @norm (TangentSpace P q) _ (nativeGradient (SystoleRay.G a ∘ d) q) ^ 2 ≤
        SystoleRay.H a (d (X.quotient q)) := by
  let Γ := X.group
  let h := X.disjoint
  let ha := ThinPartIsometryAnalytic.groups_analytic Γ
  let F := SystoleRay.G a ∘ d
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h ha
  letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) :=
    ThinPartAmbientMetric.bundle Γ h ha
  have hH : Continuous (SystoleRay.H a) :=
    (SystoleRay.H_continuous a).comp (SystoleRay.tr_continuous a)
  have hD : Continuous d := by
    letI := intrinsicPseudoMetric X
    exact hd.continuous
  apply ae_of_projection Γ h ha
  · exact measurableSet_le ((norm_measurable F).pow_const 2)
      (hH.measurable.comp (hD.measurable.comp X.quotient.continuous.measurable))
  filter_upwards [chart_bound a (pullback_lipschitz hd)] with p hp
  rw [← real_inner_self_eq_norm_sq (F := TangentSpace P (projection Γ p)),
    ThinPartAmbientMetric.installed_inner]
  change ThinPartAmbientMetric.metricMap Γ h ha (projection Γ p)
      (nativeGradient F (projection Γ p)) (nativeGradient F (projection Γ p)) ≤ _
  rw [nativeGradient, gradient_projection Γ h ha, ThinPartAmbientDivergence.projection_metric,
    fermi_pullback F]
  have hproj : X.quotient (projection Γ p) = X.projection (lift 1 p) :=
    X.projection_eq (lift 1 p)
  rw [hproj]
  exact hp

set_option maxHeartbeats 1600000 in
/-- The variable energy bound descends in the same chart and measure as the
native H¹ admission. -/
theorem gradient_sq_le (X : Surface) (a : ℝ) (d : X.carrier → ℝ)
    (hd : letI := intrinsicPseudoMetric X; LipschitzWith 1 d) :
    ∀ᵐ y ∂sourceVolume X, gradientNorm (SystoleRay.G a ∘ d) y ^ 2 ≤ SystoleRay.H a (d y) := by
  let Γ := X.group
  let h := X.disjoint
  let ha := ThinPartIsometryAnalytic.groups_analytic Γ
  let F := SystoleRay.G a ∘ d
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h ha
  letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) :=
    ThinPartAmbientMetric.bundle Γ h ha
  have hbound := ambient_gradient_sq_le X a d hd
  let g : Ambient Γ → ℝ := fun q => @norm (TangentSpace P q) _ (nativeGradient F q)
  have hn : gradientNorm F = g ∘ X.quotient.symm := by
    funext y
    exact ThinPartSourceTests.pushforward_norm Γ h X.projection X.quotient
      X.projection_eq X.localDiffeo X.pullback (nativeGradient F) y
  have hmp := ThinPartSourceVolume.inverse_measurePreserving Γ h X.projection X.quotient
    X.projection_eq X.localDiffeo X.pullback
  rw [show SystoleRay.G a ∘ d = F from rfl, hn]
  filter_upwards [hmp.quasiMeasurePreserving.ae hbound] with y hy
  change g (X.quotient.symm y) ^ 2 ≤ SystoleRay.H a (d (X.quotient (X.quotient.symm y))) at hy
  rw [X.quotient.apply_symm_apply y] at hy
  exact hy

/-- Turn the polar quotient bound into the native Rayleigh bound. -/
theorem lambda1_le_of_polar_bound (X : Surface) (a : ℝ) (ha : 0 ≤ a)
    (d : X.carrier → ℝ) (hn : ∀ y, 0 ≤ d y)
    (hd : letI := intrinsicPseudoMetric X; LipschitzWith 1 d)
    (hm : 0 < centeredMass (Model.volume X) (SystoleRay.G a ∘ d))
    (hq : (∫ y, SystoleRay.H a (d y) ∂Model.volume X) /
        centeredMass (Model.volume X) (SystoleRay.G a ∘ d) ≤ 383 / 100) :
    lambda1 X ≤ 383 / 100 := by
  rw [volume_eq] at hm hq
  let F := SystoleRay.G a ∘ d
  obtain ⟨K, hK⟩ := SystoleRay.exists_lipschitz ha
  have hF : letI := intrinsicPseudoMetric X; LipschitzWith (K + 1) F := by
    letI := intrinsicPseudoMetric X
    intro x y
    have hxy := hK (show d x ∈ Ici (0 : ℝ) from hn x) (show d y ∈ Ici (0 : ℝ) from hn y)
    have hdxy : edist (d x) (d y) ≤ intrinsicEDist X x y := by simpa only [ENNReal.coe_one, one_mul] using hd x y
    change edist (SystoleRay.G a (d x)) (SystoleRay.G a (d y)) ≤
      ((K + 1 : NNReal) : ℝ≥0∞) * intrinsicEDist X x y
    have hKle : (K : ℝ≥0∞) ≤ ((K + 1 : NNReal) : ℝ≥0∞) := by
      exact_mod_cast le_add_of_nonneg_right zero_le_one
    exact hxy.trans (mul_le_mul' hKle hdxy)
  obtain ⟨u, hu, _, _, hgrad, hE⟩ := lipschitz_native_h1 X F (K + 1) (by positivity) hF
  have hmass : centeredMass (sourceVolume X) (sourceValue X u) = centeredMass (sourceVolume X) F := by
    unfold centeredMass
    simp only [integral_congr_ae hu]
    apply integral_congr_ae
    filter_upwards [hu] with y hy
    rw [hy]
  have hpos : 0 < centeredMass (sourceVolume X) (sourceValue X u) := hmass.symm ▸ hm
  letI : IsFiniteMeasure (sourceVolume X) :=
    ⟨lt_top_iff_ne_top.mpr (by
      rw [← volume_eq]
      exact BersDraft.CutTopologySideArea.native_volume_ne_top X univ)⟩
  obtain ⟨B, hB⟩ := SystoleRay.exists_bound (SystoleRay.H_continuous a) ha
  have hH : Continuous (SystoleRay.H a) :=
    (SystoleRay.H_continuous a).comp (SystoleRay.tr_continuous a)
  have hD : Continuous d := by
    letI := intrinsicPseudoMetric X
    exact hd.continuous
  have hHInt : Integrable (fun y => SystoleRay.H a (d y)) (sourceVolume X) :=
    (integrable_const B).mono' (hH.comp hD).aestronglyMeasurable
      (ae_of_all _ fun y => by
        rw [Real.norm_eq_abs]
        change |SystoleRay.dg (SystoleRay.tr a (d y)) ^ 2 *
          (a ^ 2 + SystoleRay.tr a (d y) ^ 2)| ≤ B
        exact hB (d y) (hn y))
  have hEInt := (memLp_two_iff_integrable_sq hgrad.aestronglyMeasurable).mp hgrad
  have hle := integral_mono_ae hEInt hHInt (gradient_sq_le X a d hd)
  refine (SurfaceTheta.DoubleTrial.CenteredRayleigh.lambda1_le_trialQuotient X u hpos).trans ?_
  rw [trialQuotient, hmass, hE]
  exact (div_le_div_of_nonneg_right hle hm.le).trans hq

end Bolza.PaperSkeleton.KYGlobal.SystoleEnergy

#print axioms Bolza.PaperSkeleton.KYGlobal.SystoleEnergy.gradient_sq_le
#print axioms Bolza.PaperSkeleton.KYGlobal.SystoleEnergy.lambda1_le_of_polar_bound
