/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.NativeRotationSector
public import Bolza.NativeTrialComponentQuarter

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Covariance of native triples with values proportional to a trial component family. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.NativeRotationSector

open MeasureTheory Bundle GluedCurve
open LocalMaximalitySourceRayleigh GeneratorTransport NativeTraceCovariance
open NativeQuarterCovariance (framePerm frameSign)
open scoped ENNReal Manifold ContDiff BigOperators InnerProductSpace

attribute [local irreducible] LocalMaximalityCurveMetric.bundle

attribute [local instance] T3AxialBaseline.sourcePseudoMetric
  T3AxialBaseline.sourceCharts T3AxialBaseline.sourceManifold

local notation "PlaneModel" => 𝓘(ℝ, ThinPartFermi.Plane)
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
local notation "val" => valueLinear G.group G.disjoint
  G.projection G.quotient G.projection_eq G.localDiffeo HG A

set_option maxHeartbeats 4000000 in
set_option backward.isDefEq.respectTransparency false in
/-- A triple whose values are a common multiple of a trial component family is covariant. -/
theorem covariant_of_component :
    letI : RiemannianBundle (fun p : Space => TangentSpace PlaneModel p) := gR
    letI : IsContMDiffRiemannianBundle PlaneModel ω ThinPartFermi.Plane
      (fun p : Space => TangentSpace PlaneModel p) := reg
    letI : IsContMDiffRiemannianBundle PlaneModel 1 ThinPartFermi.Plane
      (fun p : Space => TangentSpace PlaneModel p) := IsContMDiffRiemannianBundle.of_le (n := ω) (by simp)
    ∀ {J : Type} (indices : Finset J) (coef : J → ℝ) (a b : J → ℕ) (e f : J → Fin 2) (κ : ℝ)
      (T : Fin 3 → H),
      (∀ i, (val (T i) : Space → ℝ) =ᵐ[vol]
        fun p => κ * T3NativeTrialLaws.component indices coef a b e f i p) →
      RhoCovariant G A T := by
  letI : RiemannianBundle (fun p : Space => TangentSpace PlaneModel p) := gR
  letI : IsContMDiffRiemannianBundle PlaneModel ω ThinPartFermi.Plane
    (fun p : Space => TangentSpace PlaneModel p) := reg
  letI : IsContMDiffRiemannianBundle PlaneModel 1 ThinPartFermi.Plane
    (fun p : Space => TangentSpace PlaneModel p) := IsContMDiffRiemannianBundle.of_le (n := ω) (by simp)
  intro J indices coef a b e f κ T hT
  refine (rhoCovariant_iff G A T).2 ⟨fun g i => ?_, fun i => ?_⟩
  · have hComponent (p : Space) :
        T3NativeTrialLaws.component indices coef a b e f i (g.homeomorph p) =
          trialSign g i * T3NativeTrialLaws.component indices coef a b e f (axes g i) p := by
      cases g with
      | reciprocal => exact T3NativeTrialLaws.component_reciprocal indices coef a b e f i p
      | negation => exact T3NativeTrialLaws.component_negation indices coef a b e f i p
      | cycle =>
        rw [T3NativeTrialLaws.component_cycle]
        fin_cases i <;>
          norm_num [trialSign, axes, SphereGeneratorAction.matrix, Octahedral.cycle,
            T3NativeCharacterIdentity.cyc]
    have hmp := T3NativeTrialLaws.generator_measurePreserving G g
    filter_upwards [Filter.Tendsto.eventually hmp.quasiMeasurePreserving.tendsto_ae
      (hT i), hT (axes g i)] with p hp haxis
    rw [hp, haxis, hComponent]
    ring
  · have hmp : MeasurePreserving (GlobalQuarter.homeomorph : Space → Space) vol vol :=
      T3NativeQuarter.quarter_measurePreserving G
    filter_upwards [Filter.Tendsto.eventually hmp.quasiMeasurePreserving.tendsto_ae
      (hT i), hT (framePerm i)] with p hp hq
    rw [hp, hq, NativeMemberRowsH1Quarter.component_quarter]
    ring

end Bolza.NativeRotationSector
