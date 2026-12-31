/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.AreaResponseCurvatureEnergy
import Bolza.KYBall.AreaResponseCurvatureTest
import Bolza.KYBall.ConformalBounds

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Bolza.KYBall.AreaResponseCurvature

open GluedCurve Bundle MeasureTheory WPNativeBolzaEvaluation NativeRegionTwoFamily
open scoped Manifold ContDiff ENNReal InnerProductSpace

attribute [local instance] T3AxialBaseline.sourcePseudoMetric
  T3AxialBaseline.sourceCharts T3AxialBaseline.sourceManifold

variable {G : Geometry} {x y : Fin 3 → ℝ} {hS : S_B}
  {hs : T3NativeAnalyticInputsBoundEq.bound x y < 1}
  {m : MemberCover G x y hS hs} {A : ThinPartAmbientL2.Cover G.group G.disjoint}

local notation "μ" => BolzaSpectralInput.nativeVolume G
local notation "Test" => AreaResponseCurvatureTest.lift A m
local notation "Dens" => Surface.energyDensity (x := x) (y := y) A

private theorem phi_lift_eq (forms : Surface.Forms A m)
    (hφ : Reference.Smooth m.phi) : forms.phiH1 = Reference.lift G A m.phi hφ := by
  apply Subtype.ext
  apply Lp.ext
  have hlift : (Reference.value G A (Reference.lift G A m.phi hφ) : Space → ℝ) =ᵐ[μ] m.phi :=
    T3AxialBaseline.liftSmooth_ae G A m.phi hφ
  exact forms.phi_eq.trans (Filter.EventuallyEq.symm hlift)

private theorem density_chain (forms : Surface.Forms A m) (a : ℝ) :
    ∀ᵐ p ∂μ, Dens forms.phiH1 (Test a) p =
      (Real.exp (2 * m.phi p) / 2) * Dens (Test a) (Test a) p := by
  letI := LocalMaximalityModelMetric.bundle (gC := G.metric)
  let hg := LocalMaximalityCurveDensityRegularity.cover_isometry
    G.metric G.projection G.localDiffeo G.pullback
  letI := ThinPartSourceH1.scalarNormedGroup G.group G.disjoint G.projection G.quotient
    G.projection_eq G.localDiffeo hg A
  letI := ThinPartSourceH1.scalarNormedSpace G.group G.disjoint G.projection G.quotient
    G.projection_eq G.localDiffeo hg A
  have hφ : Reference.Smooth m.phi :=
    (AreaResponseCurvatureTest.phi_smooth m).comp
      ((ThinPartRealModel.identity_to_real (M := Space)).of_le (by simp))
  let grad := ThinPartSourceH1.gradient G.group G.disjoint G.projection G.quotient
    G.projection_eq G.localDiffeo hg A
  have hφ_grad : ∀ᵐ p ∂μ, grad forms.phiH1 p =
      ThinPartSourceSmooth.gradient G.group G.disjoint G.quotient m.phi p := by
    rw [phi_lift_eq forms hφ]
    exact T3AxialBaseline.liftSmooth_gradient G A m.phi hφ
  have htest_grad := T3AxialBaseline.liftSmooth_gradient G A
    (AreaResponseCurvatureTest.centered m a) (AreaResponseCurvatureTest.smooth_centered m a)
  have hgrad : ∀ᵐ p ∂μ, grad (Test a) p =
      (2 * Real.exp (-(2 * m.phi p))) • grad forms.phiH1 p := by
    filter_upwards [hφ_grad, htest_grad] with p hp hq
    change grad (Test a) p = _ at hq
    rw [hq, AreaResponseCurvatureTest.gradient_centered, hp]
  filter_upwards [hgrad] with p hp
  let B := FrameChange.assembledMetric MeasurableFrame.canonicalCover G.rho p
  let F := (Surface.coefficient G x y p).comp
    (LocalMaximalityModelMetric.tangentEquiv p).toContinuousLinearMap.toLinearMap
  let v := LocalMaximalityModelMetric.tangentEquiv p (grad (Test a) p)
  change B (F (grad forms.phiH1 p)) v =
    (Real.exp (2 * m.phi p) / 2) * B (F (grad (Test a) p)) v
  conv_rhs => rw [hp, map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul]
  rw [← mul_assoc]
  have hh : Real.exp (2 * m.phi p) / 2 * (2 * Real.exp (-(2 * m.phi p))) = 1 := by
    rw [Real.exp_neg]
    field_simp [Real.exp_ne_zero] <;> ring
  rw [hh, one_mul]

private theorem chain_lower (forms : Surface.Forms A m) (a : ℝ) :
    forms.Q (Test a) (Test a) / 2 ≤ forms.Q forms.phiH1 (Test a) := by
  have hdiag := AreaResponseCurvatureEnergy.diagonal_integrable
    (hS := hS) (hs := hs) (A := A) (Test a)
  have hexp : Continuous (fun p => Real.exp (2 * m.phi p) / 2) :=
    (Real.continuous_exp.comp (continuous_const.mul
      (AreaResponseCurvatureTest.phi_smooth m).continuous)).div_const _
  have hbounded : ∀ᵐ p ∂μ, ‖Real.exp (2 * m.phi p) / 2‖ ≤
      (1 - Statement.k G x y ^ 2)⁻¹ / 2 := by
    exact ae_of_all _ fun p => by
      rw [Real.norm_of_nonneg (by positivity)]
      exact div_le_div_of_nonneg_right (ConformalBounds.conformal_bounds G A m p).2.1
        (by norm_num)
  have hi := hdiag.bdd_mul hexp.aestronglyMeasurable hbounded
  have hc := density_chain forms a
  rw [forms.q_eq, forms.q_eq]
  change (∫ p, Dens (Test a) (Test a) p ∂μ) / 2 ≤ ∫ p, Dens forms.phiH1 (Test a) p ∂μ
  rw [integral_congr_ae hc]
  rw [show (∫ p, Dens (Test a) (Test a) p ∂μ) / 2 =
    ∫ p, (1 / 2 : ℝ) * Dens (Test a) (Test a) p ∂μ by rw [integral_const_mul]; ring]
  apply integral_mono_ae (hdiag.const_mul _) hi
  filter_upwards [AreaResponseCurvatureEnergy.diagonal_nonneg
    (hS := hS) (hs := hs) (A := A) (Test a)] with p hp
  exact mul_le_mul_of_nonneg_right
    (by linarith [(ConformalBounds.conformal_bounds G A m p).1]) hp

/-- The KY pairing bound, with the centered test lifted into the actual reference full H1. -/
theorem pair_bound (forms : Surface.Forms A m) (d : Lp ℝ 2 μ)
    (hd : (d : Space → ℝ) =ᵐ[μ] Surface.d m) (a : ℝ)
    (hz : (∫ p, Reference.value G A (Test a) p ∂μ) = 0) :
    ((1 - Statement.k G x y) * BolzaSpectralInput.lambdaB G A /
      (2 * (1 + Statement.k G x y))) * ‖Reference.value G A (Test a)‖ ^ 2 ≤
      -inner ℝ d (Reference.value G A (Test a)) := by
  let k := Statement.k G x y
  have hk0 : 0 ≤ k := ENNReal.toReal_nonneg
  have hk1 : k < 1 := (Statement.k_le_bound G hS x y).trans_lt hs
  have hleft :=
    mul_le_mul_of_nonneg_left (AreaResponseCurvatureEnergy.rayleigh (Test a) hz)
      (div_nonneg (sub_nonneg.mpr hk1.le) (by linarith : 0 ≤ 1 + k))
  have hEnergy := AreaResponseCurvatureEnergy.energy_lower forms (Test a)
  calc
    _ = (((1 - k) / (1 + k)) *
        (BolzaSpectralInput.lambdaB G A * ‖Reference.value G A (Test a)‖ ^ 2)) / 2 := by
      change ((1 - k) * BolzaSpectralInput.lambdaB G A / (2 * (1 + k))) * _ = _
      field_simp [show 1 + k ≠ 0 by linarith] <;> ring
    _ ≤ forms.Q (Test a) (Test a) / 2 :=
      div_le_div_of_nonneg_right (hleft.trans hEnergy) (by norm_num)
    _ ≤ forms.Q forms.phiH1 (Test a) := chain_lower forms a
    _ = _ := by
      rw [forms.curvatureEquation, L2.inner_def, ← integral_neg]
      apply integral_congr_ae
      filter_upwards [hd] with p hp
      change -Surface.d m p * Reference.value G A (Test a) p =
        -inner ℝ (d p) (Reference.value G A (Test a) p)
      rw [Real.inner_apply, hp, neg_mul]

end Bolza.KYBall.AreaResponseCurvature
