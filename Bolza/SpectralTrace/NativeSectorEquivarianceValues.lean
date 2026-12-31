/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.NativeRotationSectorFrame

/-! The four real H1 laws become laws on the actual native L2 values. The proof
uses `rhoCovariant_iff` through `NativeRotationSectorFrame.generator_law` and
`quarter_law`. The comparison uses the existing actual H1 pullbacks and Lp extensionality. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.SpectralTrace.NativeSectorEquivarianceValues

open MeasureTheory Bundle GluedCurve GeneratorTransport
open NativeTraceCovariance (axes trialSign)
open NativeQuarterCovariance (framePerm frameSign)
open scoped ENNReal Manifold ContDiff

attribute [local irreducible] LocalMaximalityCurveMetric.bundle
attribute [local instance] T3AxialBaseline.sourcePseudoMetric
  T3AxialBaseline.sourceCharts T3AxialBaseline.sourceManifold

local notation "P" => 𝓘(ℝ, ThinPartFermi.Plane)
variable (G : WPNativeBolzaEvaluation.Geometry)
variable (A : ThinPartAmbientL2.Cover G.group G.disjoint)
local notation "gR" => LocalMaximalityModelMetric.bundle (gC := G.metric)
local notation "HG" => LocalMaximalityCurveDensityRegularity.cover_isometry
  G.metric G.projection G.localDiffeo G.pullback
local notation "reg" => ThinPartSourceMetricRegularity.source_analytic_bundle G.projection
  G.localDiffeo HG (LocalMaximalityCurveDensityTransport.sourceCover_surjective G.group
    G.projection G.quotient G.projection_eq)
local notation "vol" => ThinPartSourceVolume.metricVolume G.group G.disjoint G.quotient
local notation "H" => ThinPartSourceH1.ScalarH1 G.group G.disjoint G.projection G.quotient
  G.projection_eq G.localDiffeo HG A
local notation "val" => LocalMaximalitySourceRayleigh.valueLinear G.group G.disjoint
  G.projection G.quotient G.projection_eq G.localDiffeo HG A

set_option backward.isDefEq.respectTransparency false in
/-- Any L2 pullbacks with the four accepted a.e. laws act on the native values by
the corresponding signed rows. -/
theorem real_component_laws :
    letI : RiemannianBundle (fun p : Space => TangentSpace P p) := gR
    letI : IsContMDiffRiemannianBundle P ω ThinPartFermi.Plane
      (fun p : Space => TangentSpace P p) := reg
    letI : IsContMDiffRiemannianBundle P 1 ThinPartFermi.Plane
      (fun p : Space => TangentSpace P p) := IsContMDiffRiemannianBundle.of_le (n := ω) (by simp)
    ∀ (R : Generator → Lp ℝ 2 vol →ₗ[ℝ] Lp ℝ 2 vol) (Q : Lp ℝ 2 vol →ₗ[ℝ] Lp ℝ 2 vol),
      (∀ g f, (R g f : Space → ℝ) =ᵐ[vol] fun p => f (g.homeomorph p)) →
      (∀ f, (Q f : Space → ℝ) =ᵐ[vol] fun p => f (GlobalQuarter.homeomorph p)) →
    ∀ T : Fin 3 → H, NativeRotationSector.RhoCovariant G A T →
      (∀ g i, R g (val (T i)) = trialSign g i • val (T (axes g i))) ∧
      (∀ i, Q (val (T i)) = frameSign i • val (T (framePerm i))) := by
  letI : RiemannianBundle (fun p : Space => TangentSpace P p) := gR
  letI : IsContMDiffRiemannianBundle P ω ThinPartFermi.Plane
    (fun p : Space => TangentSpace P p) := reg
  letI : IsContMDiffRiemannianBundle P 1 ThinPartFermi.Plane
    (fun p : Space => TangentSpace P p) := IsContMDiffRiemannianBundle.of_le (n := ω) (by simp)
  intro R Q hR hQ T hT
  constructor
  · intro g i
    obtain ⟨Rg, hRg, _, _, _⟩ := T3NativeGeneratorAction.generator_action G A g
    have hrow := NativeRotationSectorFrame.generator_law G A T hT g Rg hRg i
    have hval : R g (val (T i)) = val (Rg (T i)) :=
      Lp.ext ((hR g (val (T i))).trans (hRg (T i)).symm)
    rw [hval, hrow, map_smul]
  · intro i
    obtain ⟨Rq, _, _, _, hRq, _, _, _, _, _⟩ := NativeQuarterAction.quarter_change_full G A
    have hrow := NativeRotationSectorFrame.quarter_law G A T hT Rq hRq i
    have hval : Q (val (T i)) = val (Rq (T i)) :=
      Lp.ext ((hQ (val (T i))).trans (hRq (T i)).symm)
    rw [hval, hrow, map_smul]

/-- A lift acting as the accepted quarter turn has fourth power acting as the
actual hyperelliptic involution. This is an identity of point actions. -/
theorem quarter_fourth_action {D : Type*} [Group D] (deck : D →* Space ≃ₜ Space) (q : D)
    (hq : deck q = GlobalQuarter.homeomorph) (p : Space) :
    deck (q ^ 4) p = GlobalReciprocal.hyperelliptic p := by
  simpa only [map_pow, hq] using
    (show (GlobalQuarter.homeomorph ^ 4) p = GlobalReciprocal.hyperelliptic p from
      GlobalQuarter.quarter_fourth p)

end Bolza.SpectralTrace.NativeSectorEquivarianceValues
