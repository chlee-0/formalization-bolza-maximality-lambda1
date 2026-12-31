/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.BolzaSpectralInputDefs
public import Bolza.NativeMemberSourceBall
public import Bolza.NativeTraceCovariance
public import Bolza.RegionTwoProductionInputs
public import Bolza.T3NativeAnalyticEnergyProofAlias

/-! Native member covers, their first eigenvalue and the production coefficient bound. -/

@[expose] public section
noncomputable section

namespace Bolza.NativeRegionTwoInstalled

open RegionTwoProductionInputs

local notation "csys" => LocalMaximalityWPNorm.evaluationConstant WPNativeBolzaEvaluation.systole

/-- The exact evaluation constant fits the production budget. -/
theorem production_csys : csys ≤ productionInputs.S := by
  unfold LocalMaximalityWPNorm.evaluationConstant
  rw [WPNativeBolzaEvaluation.denominator_factor]
  apply Real.sqrt_le_iff.mpr
  have hS : 0 ≤ productionInputs.S := by norm_num [productionInputs]
  refine ⟨hS, ?_⟩
  have hs : (1.414213562373 : ℝ) ≤ Real.sqrt 2 :=
    Real.le_sqrt_of_sq_le (by norm_num)
  have hp : (3.141592653589 : ℝ) ≤ Real.pi := by linarith only [Real.pi_gt_d20]
  have hf : (14 * 1.414213562373 - 19 : ℝ) ≤ 14 * Real.sqrt 2 - 19 := by
    linarith only [hs]
  have hpos : 0 < 14 * Real.sqrt (2 : ℝ) - 19 := by linarith only [hs]
  apply (div_le_iff₀ (mul_pos (mul_pos (by norm_num) Real.pi_pos) hpos)).mpr
  have hmul : 3.141592653589 * (14 * 1.414213562373 - 19) ≤
      Real.pi * (14 * Real.sqrt 2 - 19) :=
    mul_le_mul hp hf (by norm_num) Real.pi_pos.le
  calc
    3 ≤ productionInputs.S ^ 2 * (4 * (3.141592653589 * (14 * 1.414213562373 - 19))) := by
      norm_num [productionInputs]
    _ ≤ productionInputs.S ^ 2 * (4 * (Real.pi * (14 * Real.sqrt 2 - 19))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmul (by norm_num))
        (sq_nonneg _)
    _ = _ := by ring

end Bolza.NativeRegionTwoInstalled

namespace Bolza.NativeRegionTwoFamily

attribute [local irreducible] LocalMaximalityCurveMetric.bundle

open MeasureTheory Bundle GluedCurve CurveAtlas Complex
open ThinPartEmbeddedCollar ThinPartAmbientCharts LocalMaximalityCurveDensityTransport
open RegionTwoProductionInputs NativeRegionTwoInstalled QuarticBudgetMonotone
open scoped ENNReal Manifold ContDiff BigOperators InnerProductSpace UpperHalfPlane ComplexConjugate

attribute [local instance] T3AxialBaseline.sourcePseudoMetric
  T3AxialBaseline.sourceCharts T3AxialBaseline.sourceManifold

local notation "PlaneModel" => 𝓘(ℝ, ThinPartFermi.Plane)
local notation "radius" => (2483 / 10000 : ℝ)
local notation "csys" => LocalMaximalityWPNorm.evaluationConstant WPNativeBolzaEvaluation.systole
local notation "ComplexModel" => 𝓘(ℝ, ℂ)

local notation "curveMu" => fun (G : WPNativeBolzaEvaluation.Geometry) (x y : Fin 3 → ℝ) =>
  T3QuadraticDictionary.mu G (T3NativeWPUnits.normalizedDirection G x y)
local notation "curveMetric" => fun (G : WPNativeBolzaEvaluation.Geometry) (x y : Fin 3 → ℝ) =>
  LocalMaximalityCurveMetric.bundle (g0 := G.metric) (curveMu G x y)
    (T3QuadraticDictionary.mu_compatible G (T3NativeWPUnits.normalizedDirection G x y))
    MeasurableFrame.canonicalCover

set_option autoImplicit false in
/-- Cover, conformal factor and holomorphicity on a native member. -/
structure MemberCover (G : WPNativeBolzaEvaluation.Geometry) (x y : Fin 3 → ℝ)
    (hSB : WPNativeBolzaEvaluation.S_B)
    (hsmall : T3NativeAnalyticInputsBoundEq.bound x y < 1) where
  phi : Space → ℝ
  prh : ℍ → Space
  smh : letI := LocalMaximalityCurveModelVolume.baseMetric
    letI := ThinPartRealModel.chartedSpace Space
    IsLocalDiffeomorph ComplexModel PlaneModel ω prh
  hgh : ∀ (z : ℍ) (v u : TangentSpace ComplexModel z),
    (curveMetric G x y phi
      ((T3NativeAnalyticEnergyProofAlias.inputs hSB G x y hsmall).2.2.1)).g.inner (prh z)
      (mfderiv ComplexModel ComplexModel prh z v) (mfderiv ComplexModel ComplexModel prh z u) =
      ThinPartFermi.upperMetric z (ThinPartFermiCovering.realTangent z v)
        (ThinPartFermiCovering.realTangent z u)
  Γh : Subgroup (ℍ ≃ᵢ ℍ)
  hh : LocalDisjoint Γh
  eh : Ambient Γh ≃ₜ Space
  eph : ∀ z, eh (ambientProjection Γh z) = prh z
  hhol : ∀ (i : Bool) (k : Kind), DifferentiableOn ℂ
    (fun z => (LocalMaximalityCurveRho.coordinate (g0 := G.metric) i k z : ℂ) *
      conj (LocalMaximalityCurveMu.chartValue
        (T3QuadraticDictionary.mu G (T3NativeWPUnits.normalizedDirection G x y))
        i k z)) (chart i k).target
  Ah : ThinPartAmbientL2.Cover Γh hh

set_option autoImplicit false in
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
/-- The intrinsic first positive spectral value of the member's deformed metric. -/
def memberLambda {G : WPNativeBolzaEvaluation.Geometry} {x y : Fin 3 → ℝ}
    {hSB : WPNativeBolzaEvaluation.S_B} {hsmall : T3NativeAnalyticInputsBoundEq.bound x y < 1}
    (m : MemberCover G x y hSB hsmall) : ℝ := by
  letI := LocalMaximalityCurveModelVolume.baseMetric
  letI := ThinPartRealModel.chartedSpace Space
  letI : IsManifold PlaneModel ω Space := ThinPartRealModel.analytic_manifold
  let hi := T3NativeAnalyticEnergyProofAlias.inputs hSB G x y hsmall
  let gH := curveMetric G x y m.phi hi.2.2.1
  letI : RiemannianBundle (fun p : Space => TangentSpace PlaneModel p) :=
    LocalMaximalityModelMetric.bundle (gC := gH)
  let hGH := LocalMaximalityCurveDensityRegularity.cover_isometry gH m.prh m.smh m.hgh
  letI : IsContMDiffRiemannianBundle PlaneModel ω ThinPartFermi.Plane
      (fun p : Space => TangentSpace PlaneModel p) :=
    ThinPartSourceMetricRegularity.source_analytic_bundle m.prh m.smh hGH
      (sourceCover_surjective m.Γh m.prh m.eh m.eph)
  letI : IsContMDiffRiemannianBundle PlaneModel 1 ThinPartFermi.Plane
      (fun p : Space => TangentSpace PlaneModel p) :=
    IsContMDiffRiemannianBundle.of_le (n := ω) (by simp)
  exact ThinPartIntrinsicSpectrum.lambda1 (M := Space)

set_option autoImplicit false in
/-- The production bound dominates the native bound at every admitted WP size. -/
theorem production_bound (xh yh : Fin 3 → ℝ) (hs : ℝ) (hr : hs ∈ Set.Ioc 0 radius)
    (hu : TraceQuadSlot.sq xh + TraceQuadSlot.sq yh = 1) :
    T3NativeAnalyticInputsBoundEq.bound (hs • T3Corrector.DT xh) (hs • T3Corrector.DT yh)
      ≤ productionInputs.k hs ∧
      0 < productionInputs.k hs ∧ productionInputs.k hs < 1 := by
  have he : T3NativeAnalyticInputsBoundEq.bound (hs • T3Corrector.DT xh)
      (hs • T3Corrector.DT yh) = hs * csys := by
    rw [NativeFamilyDirection.bound_scaled hs hr.1.le, NativeFamilyDirection.unit_bound xh yh hu]
  have hS : 0 < productionInputs.S := RegionTwoProductionInputs.valid.1
  have hUpper : productionInputs.S ≤ NativeMemberSourceBall.sourceS := by
    apply Real.le_sqrt_of_sq_le
    norm_num [productionInputs]
  refine ⟨?_, mul_pos hS hr.1, ?_⟩
  · rw [he, mul_comm hs csys, Inputs.k]
    exact mul_le_mul_of_nonneg_right production_csys hr.1.le
  · have hle := mul_le_mul_of_nonneg_right hUpper hr.1.le
    have ht := mul_le_mul_of_nonneg_left hr.2 NativeMemberSourceBall.sourceS_pos.le
    exact (hle.trans ht).trans_lt (NativeMemberSourceBall.source_ball.trans (by norm_num))

end Bolza.NativeRegionTwoFamily

run_cmd do
  for n in [``Bolza.NativeRegionTwoInstalled.production_csys,
      ``Bolza.NativeRegionTwoFamily.MemberCover, ``Bolza.NativeRegionTwoFamily.memberLambda,
      ``Bolza.NativeRegionTwoFamily.production_bound] do
    let info ← Lean.getConstInfo n
    if info.type.hasSorry then Lean.throwError m!"{n}: recovery in type"
    if let some value := info.value? then
      if value.hasSorry then Lean.throwError m!"{n}: recovery in value"

#print axioms Bolza.NativeRegionTwoInstalled.production_csys
#print axioms Bolza.NativeRegionTwoFamily.MemberCover
#print axioms Bolza.NativeRegionTwoFamily.memberLambda
#print axioms Bolza.NativeRegionTwoFamily.production_bound
