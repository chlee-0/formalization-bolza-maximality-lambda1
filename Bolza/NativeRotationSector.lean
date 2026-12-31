/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.NativeRotationSectorDefs
public import Bolza.T3NativeTrialLaws

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! The native rotation sector is orthogonal to constants. -/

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
local notation "M0n" => massForm G.group G.disjoint
  G.projection G.quotient G.projection_eq G.localDiffeo HG A
local notation "one0" => LocalMaximalitySourceRayleigh.one G.group G.disjoint
  G.projection G.quotient G.projection_eq G.localDiffeo HG A

/-- For each index, a generator fixes the index and reverses its sign. -/
theorem odd_generator (i : Fin 3) : ∃ k : Generator, axes k i = i ∧ trialSign k i = -1 := by
  fin_cases i
  · exact ⟨.reciprocal, rfl, by
      norm_num [trialSign, axes, SphereGeneratorAction.matrix, Octahedral.turnX]⟩
  · exact ⟨.negation, rfl, by
      norm_num [trialSign, axes, SphereGeneratorAction.matrix, Octahedral.turnZ]⟩
  · exact ⟨.reciprocal, rfl, by
      norm_num [trialSign, axes, SphereGeneratorAction.matrix, Octahedral.turnX]⟩

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Every component of a covariant triple has mean zero. -/
theorem covariant_integral_zero :
    letI : RiemannianBundle (fun p : Space => TangentSpace PlaneModel p) := gR
    letI : IsContMDiffRiemannianBundle PlaneModel ω ThinPartFermi.Plane
      (fun p : Space => TangentSpace PlaneModel p) := reg
    letI : IsContMDiffRiemannianBundle PlaneModel 1 ThinPartFermi.Plane
      (fun p : Space => TangentSpace PlaneModel p) := IsContMDiffRiemannianBundle.of_le (n := ω) (by simp)
    ∀ T : Fin 3 → H, RhoCovariant G A T → ∀ i, ∫ p, (val (T i) : Space → ℝ) p ∂vol = 0 := by
  letI : RiemannianBundle (fun p : Space => TangentSpace PlaneModel p) := gR
  letI : IsContMDiffRiemannianBundle PlaneModel ω ThinPartFermi.Plane
    (fun p : Space => TangentSpace PlaneModel p) := reg
  letI : IsContMDiffRiemannianBundle PlaneModel 1 ThinPartFermi.Plane
    (fun p : Space => TangentSpace PlaneModel p) := IsContMDiffRiemannianBundle.of_le (n := ω) (by simp)
  intro T hT i
  obtain ⟨hgen, -⟩ := (rhoCovariant_iff G A T).1 hT
  have hint : ∀ (k : Generator) (f : Space → ℝ) (r : ℝ), r = -1 →
      ((fun p => f (k.homeomorph p)) =ᵐ[vol] fun p => r * f p) → ∫ p, f p ∂vol = 0 := by
    intro k f r hr hf
    have hmpk : MeasurePreserving (k.homeomorph : Space → Space) vol vol :=
      T3NativeTrialLaws.generator_measurePreserving G k
    have h1 := hmpk.integral_comp k.homeomorph.measurableEmbedding f
    rw [integral_congr_ae hf, integral_const_mul, hr] at h1
    linarith
  obtain ⟨k, hax, hs⟩ := odd_generator i
  have hf := hgen k i
  rw [hax] at hf
  exact hint k (val (T i) : Space → ℝ) (trialSign k i) hs hf

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The sector is orthogonal to the constant: `M0n one0 v = 0` for every `v` in it. -/
theorem sector_mean_zero :
    letI : RiemannianBundle (fun p : Space => TangentSpace PlaneModel p) := gR
    letI : IsContMDiffRiemannianBundle PlaneModel ω ThinPartFermi.Plane
      (fun p : Space => TangentSpace PlaneModel p) := reg
    letI : IsContMDiffRiemannianBundle PlaneModel 1 ThinPartFermi.Plane
      (fun p : Space => TangentSpace PlaneModel p) := IsContMDiffRiemannianBundle.of_le (n := ω) (by simp)
    ∀ v ∈ rhoSector G A, M0n one0 v = 0 := by
  letI : RiemannianBundle (fun p : Space => TangentSpace PlaneModel p) := gR
  letI : IsContMDiffRiemannianBundle PlaneModel ω ThinPartFermi.Plane
    (fun p : Space => TangentSpace PlaneModel p) := reg
  letI : IsContMDiffRiemannianBundle PlaneModel 1 ThinPartFermi.Plane
    (fun p : Space => TangentSpace PlaneModel p) := IsContMDiffRiemannianBundle.of_le (n := ω) (by simp)
  have hle : rhoSector G A ≤ LinearMap.ker (M0n one0) := by
    refine (Submodule.span_le (R := ℝ)
      (s := {v | ∃ T : Fin 3 → H, RhoCovariant G A T ∧ ∃ i, v = T i})).mpr ?_
    rintro v ⟨T, hT, i, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, LocalMaximalitySourceRayleigh.mass_one]
    exact covariant_integral_zero G A T hT i
  intro v hv
  exact LinearMap.mem_ker.mp (hle hv)

end Bolza.NativeRotationSector
