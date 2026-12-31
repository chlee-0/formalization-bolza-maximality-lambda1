/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.BolzaSpectralInputDefs
public import Bolza.GluedCurve
public import Bolza.LocalMaximalityCurveDensityRegularity
public import Bolza.LocalMaximalityCurveDensityTransport
public import Bolza.LocalMaximalityModelMetric
public import Bolza.LocalMaximalitySourceRayleigh
public import Bolza.NativeRotationSector
public import Bolza.T3AxialBaseline
public import Bolza.ThinPartAmbientL2
public import Bolza.ThinPartFermi
public import Bolza.ThinPartSourceH1
public import Bolza.ThinPartSourceMetricRegularity
public import Bolza.ThinPartSourceOperator
public import Bolza.WPNativeBolzaEvaluation

/-! Rotation-sector gap propositions for the general-geometry proofs. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

namespace Bolza.TheoryTop.Marked.Gap

open BolzaSpectralInput (eigenspace nativeVolume)
open Set Topology Bundle MeasureTheory
open scoped Manifold ContDiff UpperHalfPlane ENNReal InnerProductSpace
open GluedCurve ThinPartFermi
local notation "P" => 𝓘(ℝ,ThinPartFermi.Plane)
attribute [local instance] T3AxialBaseline.sourcePseudoMetric
  T3AxialBaseline.sourceCharts T3AxialBaseline.sourceManifold

variable (G : WPNativeBolzaEvaluation.Geometry)
  (A : ThinPartAmbientL2.Cover G.group G.disjoint)
local notation "gR" => LocalMaximalityModelMetric.bundle (gC:=G.metric)
local notation "HG" => LocalMaximalityCurveDensityRegularity.cover_isometry
  G.metric G.projection G.localDiffeo G.pullback
local notation "reg" => ThinPartSourceMetricRegularity.source_analytic_bundle G.projection
  G.localDiffeo HG (LocalMaximalityCurveDensityTransport.sourceCover_surjective G.group
    G.projection G.quotient G.projection_eq)
local notation "H0" => ThinPartSourceH1.ScalarH1 G.group G.disjoint G.projection G.quotient
  G.projection_eq G.localDiffeo HG A
local notation "sv" => ThinPartSourceH1.value G.group G.disjoint G.projection G.quotient
  G.projection_eq G.localDiffeo HG A
local notation "D0n" => LocalMaximalitySourceRayleigh.energyForm G.group G.disjoint
  G.projection G.quotient G.projection_eq G.localDiffeo HG A
local notation "M0n" => LocalMaximalitySourceRayleigh.massForm G.group G.disjoint
  G.projection G.quotient G.projection_eq G.localDiffeo HG A
local notation "one0" => LocalMaximalitySourceRayleigh.one G.group G.disjoint
  G.projection G.quotient G.projection_eq G.localDiffeo HG A

/-- The gap at ten in native form language for an orthonormal first eigenframe. -/
abbrev NativeGap : Prop :=
    letI : RiemannianBundle (fun p : Space => TangentSpace P p) := gR
    letI : IsContMDiffRiemannianBundle P ω Plane (fun p : Space => TangentSpace P p) := reg
    letI : IsContMDiffRiemannianBundle P 1 Plane (fun p : Space => TangentSpace P p) :=
      IsContMDiffRiemannianBundle.of_le (n:=ω) (by simp)
    ∀ E : Fin 3 → H0, (∀ i, sv (E i) ∈ eigenspace G A) →
      (∀ i j, M0n (E i) (E j) = if i = j then 1 else 0) →
      ∀ r ∈ NativeRotationSector.rhoSector G A, M0n one0 r = 0 → (∀ i, M0n (E i) r = 0) →
        (10 : ℝ) * M0n r r ≤ D0n r r

/-- The native H1 gap at ten for sector functions of zero mean orthogonal to
the entire first eigenspace. -/
abbrev SectorGap : Prop :=
    letI : RiemannianBundle (fun p : Space => TangentSpace P p) := gR
    letI : IsContMDiffRiemannianBundle P ω Plane (fun p : Space => TangentSpace P p) := reg
    letI : IsContMDiffRiemannianBundle P 1 Plane (fun p : Space => TangentSpace P p) :=
      IsContMDiffRiemannianBundle.of_le (n:=ω) (by simp)
    ∀ u : H0, u ∈ NativeRotationSector.rhoSector G A →
      (∫ p, sv u p ∂nativeVolume G) = 0 →
      sv u ∈ (eigenspace G A)ᗮ →
      (10 : ℝ) * ‖sv u‖ ^ 2 ≤
        ThinPartSourceOperator.dirichlet G.group G.disjoint G.projection G.quotient
          G.projection_eq G.localDiffeo HG A u u

end Bolza.TheoryTop.Marked.Gap
