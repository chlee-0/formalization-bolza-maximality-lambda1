/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.BolzaSpectralInputDefs
import Bolza.KYBall.Reference
import Bolza.SpectralTrace.EigenRegularityNative

/-! The native Dirichlet pairing and weak first-eigenvector identity.
The weak identity gives energy orthogonality from mass orthogonality. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Bolza.KYBall.HLineMinMax

open GluedCurve MeasureTheory Bundle
open scoped ContDiff ENNReal InnerProductSpace Manifold UpperHalfPlane
open BolzaSpectralInput (eigenspace lambdaB nativeVolume)

attribute [local instance] T3AxialBaseline.sourcePseudoMetric
  T3AxialBaseline.sourceCharts T3AxialBaseline.sourceManifold

variable (G : WPNativeBolzaEvaluation.Geometry)
  (A : ThinPartAmbientL2.Cover G.group G.disjoint)

local notation "P" => 𝓘(ℝ, ThinPartFermi.Plane)
local notation "gR" => LocalMaximalityModelMetric.bundle (gC := G.metric)
local notation "HG" => LocalMaximalityCurveDensityRegularity.cover_isometry
  G.metric G.projection G.localDiffeo G.pullback

theorem energy_eq_dirichlet (w u : Reference.H1 G A) :
    letI := gR
    Reference.energy G A w u =
      ThinPartSourceOperator.dirichlet G.group G.disjoint G.projection G.quotient
        G.projection_eq G.localDiffeo HG A w u := by
  letI := gR
  letI := ThinPartSourceMetricRegularity.source_analytic_bundle G.projection G.localDiffeo HG
    (T3NativeWPCover.surjective G)
  letI : IsContMDiffRiemannianBundle P 1 ThinPartFermi.Plane
      (fun p : Space => TangentSpace P p) :=
    IsContMDiffRiemannianBundle.of_le (n := ω) (by simp)
  rw [Reference.energy, LocalMaximalitySourceRayleigh.energy_apply]

/-- A first eigenvector lifts to H¹ and its Dirichlet pairing against an
L²-orthogonal trial vanishes by the weak eigen-equation. -/
theorem first_energy_orthogonal
    {x : Lp ℝ 2 (nativeVolume G)} (hx : x ∈ eigenspace G A)
    (u : Reference.H1 G A) (hu : Reference.value G A u ∈ (eigenspace G A)ᗮ) :
    ∃ w : Reference.H1 G A, Reference.value G A w = x ∧ Reference.energy G A w u = 0 := by
  letI := LocalMaximalityModelMetric.bundle (gC := G.metric)
  have hEig : x ∈ SpectralTrace.EigenRegularityNative.eigenspaceAt G A (lambdaB G A) := hx
  obtain ⟨w, hw, hweak⟩ := SpectralTrace.EigenRegularityNative.eigenspace_weak G A hEig
  refine ⟨w, hw, ?_⟩
  rw [energy_eq_dirichlet, hweak,
    ((eigenspace G A).mem_orthogonal _).mp hu x hx, mul_zero]

end Bolza.KYBall.HLineMinMax
