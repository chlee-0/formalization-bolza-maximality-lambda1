/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinBalancedCut.ChartTestAssembly
public import Bolza.ThinBalancedCut.TrialChartGradient

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Bolza.ThinBalancedCut.NativeTrialGradient

open Topology MeasureTheory Filter Set Bundle
open scoped ContDiff Manifold Bundle UpperHalfPlane ENNReal InnerProductSpace
open PaperSkeleton.Model PaperSkeleton.Geodesics
open ThinBalancedCut.Distance ThinBalancedCut.TrialChartEnergy ThinBalancedCut.TrialChartGradient
open ThinBalancedCut.GradientDescent ThinBalancedCut.ChartTestAssembly
open ThinPartFermi ThinPartEmbeddedCollar ThinPartAmbientCharts ThinPartAmbientDivergence
open ThinPartAmbientSmoothScalar (smoothGradient planarGradient projection_surjective)
local notation "P" => 𝓘(ℝ, Plane)

variable {X : Surface}
local notation "Γ" => X.group
local notation "h" => X.disjoint
local notation "ha" => ThinPartIsometryAnalytic.groups_analytic X.group
local notation "A" => Ambient X.group
local notation "μ" => ThinPartAmbientVolume.metricVolume X.group X.disjoint
local notation "Test" => ThinPartAmbientWeakTests.TestField Γ h ha

/-- The literal side trial pulled to the native quotient. -/
def value (c : BalancedCut X) (b : Bool) (W : ℝ) : A → ℝ :=
  sideTrial c b W ∘ X.quotient

/-- The descended Fermi derivative of the literal side trial. -/
def gradient (c : BalancedCut X) (b : Bool) (W : ℝ) : A → Plane :=
  smoothGradient Γ h (value c b W)

private theorem value_lift (c : BalancedCut X) (b : Bool) (W : ℝ) :
    value c b W ∘ projection Γ = trialInCoordinates c b W := by
  funext p
  change sideTrial c b W (X.quotient (ambientProjection Γ (lift 1 p))) =
    sideTrial c b W (X.projection (lift 1 p))
  rw [X.projection_eq]

/-- This gradient vanishes at each native point off the chosen side. -/
theorem gradient_zero (c : BalancedCut X) (b : Bool) (W : ℝ) (hW : 0 < W)
    (q : A) (hq : X.quotient q ∉ c.side b) :
    gradient c b W q = 0 := by
  letI := chartedSpace Γ h
  obtain ⟨p, rfl⟩ := ThinPartAmbientSmoothScalar.projection_surjective Γ h ha q
  change X.quotient (ambientProjection Γ (lift 1 p)) ∉ c.side b at hq
  rw [X.projection_eq] at hq
  unfold gradient
  rw [gradient_projection Γ h ha, value_lift c b W, chart_gradient_zero_off_side c b W hW p hq, map_zero]

private theorem density_measurable (c : BalancedCut X) (b : Bool) (W : ℝ) :
    Measurable (ThinBalancedCut.Mass.sideEnergyDensity c b W) := by
  have hq : Measurable (ThinBalancedCut.Mass.deficitWeight W) := by
    unfold ThinBalancedCut.Mass.deficitWeight
    exact (show Measurable (fun r : ℝ => ENNReal.ofReal (Real.cos (Real.pi * r / (2 * W)) ^ 2))
      from by fun_prop).indicator measurableSet_Ioc
  exact (measurable_const.mul
    (ENNReal.measurable_toReal.comp (hq.comp (cutDistance_measurable c)))).indicator
      (c.openSide b).measurableSet

private theorem density_le (c : BalancedCut X) (b : Bool) (W : ℝ) (y : X.carrier) :
    ThinBalancedCut.Mass.sideEnergyDensity c b W y ≤ (Real.pi / (2 * W)) ^ 2 := by
  classical
  by_cases hy : y ∈ c.side b
  · rw [ThinBalancedCut.Mass.sideEnergyDensity, indicator_of_mem hy, ThinBalancedCut.Mass.deficitWeight]
    by_cases hd : cutDistance c y ∈ Ioc 0 W
    · rw [indicator_of_mem hd, ENNReal.toReal_ofReal (sq_nonneg _)]
      exact mul_le_of_le_one_right (sq_nonneg _) (Real.cos_sq_le_one _)
    · simpa [indicator_of_notMem hd] using (sq_nonneg (Real.pi / (2 * W)))
  · simpa [ThinBalancedCut.Mass.sideEnergyDensity, indicator_of_notMem hy] using
      (sq_nonneg (Real.pi / (2 * W)))

/-- The installed squared tangent norm is a measurable native load. -/
theorem energy_measurable (c : BalancedCut X) (b : Bool) (W : ℝ) :
    letI := chartedSpace Γ h
    letI := analytic_manifold Γ h ha
    letI : RiemannianBundle (fun q : A => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
    Measurable (fun q => @norm (TangentSpace P q) _ (gradient c b W q) ^ 2) := by
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h ha
  letI : RiemannianBundle (fun q : A => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
  let C := ThinPartAmbientL2.canonicalCover Γ h
  have hm := C.components_measurable ha (gradient c b W)
    (gradient_measurable Γ h ha (value c b W))
  have he (q : A) := C.norm_sq ha (gradient c b W) q
  simp_rw [he]
  exact (hm.fst.pow_const 2).add (hm.snd.pow_const 2)

/-- The chart energy estimate holds almost everywhere on the actual native metric volume. -/
theorem energy_ae (c : BalancedCut X) (b : Bool) (W : ℝ) (hW : 0 < W) :
    letI := chartedSpace Γ h
    letI := analytic_manifold Γ h ha
    letI : RiemannianBundle (fun q : A => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
    ∀ᵐ q ∂μ, @norm (TangentSpace P q) _ (gradient c b W q) ^ 2 ≤
      ThinBalancedCut.Mass.sideEnergyDensity c b W (X.quotient q) := by
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h ha
  letI : RiemannianBundle (fun q : A => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
  apply ae_of_projection Γ h ha
  · exact measurableSet_le (energy_measurable c b W)
      ((density_measurable c b W).comp X.quotient.continuous.measurable)
  filter_upwards [chart_gradient_energy_ae c b W hW] with p hp
  rw [← real_inner_self_eq_norm_sq (F := TangentSpace P (projection Γ p)),
    ThinPartAmbientMetric.installed_inner]
  simp only [gradient, gradient_projection Γ h ha, projection_metric Γ h ha, value_lift c b W]
  change _ ≤ ThinBalancedCut.Mass.sideEnergyDensity c b W
    (X.quotient (ambientProjection Γ (lift 1 p)))
  rw [X.projection_eq]
  exact hp

theorem energy_integrable (c : BalancedCut X) (b : Bool) (W : ℝ) (hW : 0 < W) :
    letI := chartedSpace Γ h
    letI := analytic_manifold Γ h ha
    letI : RiemannianBundle (fun q : A => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
    Integrable (fun q => @norm (TangentSpace P q) _ (gradient c b W q) ^ 2) μ := by
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h ha
  letI : RiemannianBundle (fun q : A => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
  letI : CompactSpace A := X.quotient.symm.compactSpace
  letI := ThinPartUniformizingAction.finite_volume Γ h ha
  apply (integrable_const ((Real.pi / (2 * W)) ^ 2)).mono' (energy_measurable c b W).aestronglyMeasurable
  filter_upwards [energy_ae c b W hW] with q hq
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact hq.trans (density_le c b W (X.quotient q))

/-- The whole native weak identity for the descended trial gradient and its given L² class. -/
theorem weak_identity (c : BalancedCut X) (b : Bool) (W : ℝ) (hW : 0 < W)
    (u : ThinPartAmbientWeakGraph.Scalar Γ h) (hu : u =ᵐ[μ] value c b W) :
    ThinPartSourceH1.NativeIdentity Γ h u (gradient c b W) := by
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h ha
  letI : RiemannianBundle (fun q : A => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
  let C := ThinPartAmbientL2.canonicalCover Γ h
  let V := gradient c b W
  let f := value c b W
  have hV := gradient_measurable Γ h ha f
  let s := ThinPartAmbientWeakGraph.stateOfField C ha u V hV (energy_integrable c b W hW)
  have hI (Y : Test) : Integrable (fun q => u q * divergence Γ h Y.field q) μ :=
    (Lp.memLp u).integrable_mul (ThinPartAmbientWeakTests.divergence_memLp Γ h ha Y)
  have hAE (Y : Test) : (fun q => u q * divergence Γ h Y.field q) =ᵐ[μ]
      (fun q => f q * divergence Γ h Y.field q) := by
    filter_upwards [hu] with q hq
    rw [hq]
  have hJ (Y : Test) :
      Integrable (fun q => @inner ℝ (TangentSpace P q) _ (V q) (Y.field q)) μ := by
    apply (ThinPartAmbientWeakGraph.pairing_integrable C ha s Y).congr
    filter_upwards [ThinPartAmbientWeakGraph.stateOfField_gradient C ha u V hV
      (energy_integrable c b W hW)] with q hq
    rw [hq]
  have hfI (Y : Test) : Integrable (fun q => f q * divergence Γ h Y.field q) μ :=
    (hI Y).congr (hAE Y)
  intro Y
  refine ⟨hI Y, hJ Y, (integral_congr_ae (hAE Y)).trans ?_⟩
  apply all_test_identities Γ h ha f V hfI hJ _ Y
  intro z Z hs
  apply chart_test_identity Γ h ha f z Z hs (hfI Z).aestronglyMeasurable (hJ Z).aestronglyMeasurable
  rw [value_lift c b W]
  exact trial_weighted_flux c b W hW

end Bolza.ThinBalancedCut.NativeTrialGradient
