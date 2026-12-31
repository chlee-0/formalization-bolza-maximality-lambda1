/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.NativeFamilyHolCore
public import Bolza.NativeRegionTwoFamily
public import Bolza.ThinPartAnalyticDeck

@[expose] public section
noncomputable section

namespace Bolza.NativeMemberCover

attribute [local irreducible] LocalMaximalityCurveMetric.bundle

open Bundle Complex GluedCurve CurveAtlas ThinPartFermi
open scoped ContDiff Manifold UpperHalfPlane ComplexConjugate

local notation "ComplexModel" => 𝓘(ℝ, ℂ)
local notation "PlaneModel" => 𝓘(ℝ, Plane)
local notation "nativeMu" => fun (G : WPNativeBolzaEvaluation.Geometry) (x y : Fin 3 → ℝ) =>
  T3QuadraticDictionary.mu G (T3NativeWPUnits.normalizedDirection G x y)

set_option autoImplicit false in
/-- The chart quadratic coefficient for the normalized native direction is holomorphic. -/
theorem chart_holomorphic (G : WPNativeBolzaEvaluation.Geometry) (x y : Fin 3 → ℝ)
    (i : Bool) (k : Kind) : DifferentiableOn ℂ
      (fun z => (LocalMaximalityCurveRho.coordinate (g0 := G.metric) i k z : ℂ) *
        conj (LocalMaximalityCurveMu.chartValue (nativeMu G x y) i k z)) (chart i k).target := by
  exact NativeFamilyHol.native_hhol G x y i k

set_option autoImplicit false in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
/-- A surjective analytic covering with the literal member metric pullback supplies the
native deck group, its quotient and the countable chart cover used by the producer. -/
def ofCovering (G : WPNativeBolzaEvaluation.Geometry) (x y : Fin 3 → ℝ)
    (hSB : WPNativeBolzaEvaluation.S_B)
    (hsmall : T3NativeAnalyticInputsBoundEq.bound x y < 1)
    (phi : Space → ℝ) (prh : ℍ → Space)
    (smh : letI := LocalMaximalityCurveModelVolume.baseMetric
      letI := ThinPartRealModel.chartedSpace Space
      IsLocalDiffeomorph ComplexModel PlaneModel ω prh)
    (hgh : ∀ (z : ℍ) (v u : TangentSpace ComplexModel z),
      (LocalMaximalityCurveMetric.bundle (g0 := G.metric) (nativeMu G x y)
        (T3QuadraticDictionary.mu_compatible G (T3NativeWPUnits.normalizedDirection G x y))
        MeasurableFrame.canonicalCover phi
        (T3NativeAnalyticEnergyProofAlias.inputs hSB G x y hsmall).2.2.1).g.inner (prh z)
          (mfderiv ComplexModel ComplexModel prh z v) (mfderiv ComplexModel ComplexModel prh z u) =
        upperMetric z (ThinPartFermiCovering.realTangent z v)
          (ThinPartFermiCovering.realTangent z u))
    (cov : IsCoveringMap prh) (surj : Function.Surjective prh) :
    NativeRegionTwoFamily.MemberCover G x y hSB hsmall := by
  let gH := LocalMaximalityCurveMetric.bundle (g0 := G.metric) (nativeMu G x y)
    (T3QuadraticDictionary.mu_compatible G (T3NativeWPUnits.normalizedDirection G x y))
    MeasurableFrame.canonicalCover phi
    (T3NativeAnalyticEnergyProofAlias.inputs hSB G x y hsmall).2.2.1
  letI := LocalMaximalityCurveModelVolume.baseMetric
  letI := ThinPartRealModel.chartedSpace Space
  letI : IsManifold PlaneModel ω Space := ThinPartRealModel.analytic_manifold
  letI : RiemannianBundle (fun p : Space => TangentSpace PlaneModel p) :=
    LocalMaximalityModelMetric.bundle (gC := gH)
  have hm := LocalMaximalityCurveDensityRegularity.cover_isometry gH prh smh hgh
  let Γh := ThinPartAnalyticDeck.nativeGroup prh smh hm
  let hh := ThinPartAnalyticDeck.native_localDisjoint prh smh hm cov surj
  exact {
    phi := phi
    prh := prh
    smh := smh
    hgh := hgh
    Γh := Γh
    hh := hh
    eh := ThinPartAnalyticDeck.sourceHomeomorph prh smh hm cov surj
    eph := ThinPartAnalyticDeck.sourceHomeomorph_projection prh smh hm cov surj
    hhol := chart_holomorphic G x y
    Ah := ThinPartAmbientL2.canonicalCover Γh hh }

end Bolza.NativeMemberCover

#print axioms Bolza.NativeMemberCover.chart_holomorphic
#print axioms Bolza.NativeMemberCover.ofCovering
