/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.T3NativeTrialFrame
public import Bolza.ThinPartVertexNamedTrial

import Mathlib.Tactic.NormNum

/-! The native H¹ lift of the literal sixteen-term Temple trial. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.NativeMemberUnionTemple

open MeasureTheory Bundle GluedCurve LocalMaximalitySourceRayleigh
open scoped ENNReal Manifold ContDiff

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
local notation "templeComponent" => T3NativeTrialLaws.component
  (Finset.univ : Finset (Fin 16)) ThinPartVertexNamedTrial.realCoef
  ThinPartVertexNamedTrial.a ThinPartVertexNamedTrial.b ThinPartVertexNamedTrial.c
  ThinPartVertexNamedTrial.d

local notation "templeTrial" => T3NativeTrialFrame.native_trial_hypotheses G A
  (Finset.univ : Finset (Fin 16)) ThinPartVertexNamedTrial.realCoef
  ThinPartVertexNamedTrial.a ThinPartVertexNamedTrial.b ThinPartVertexNamedTrial.c
  ThinPartVertexNamedTrial.d

set_option autoImplicit false in
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 16384 in
set_option linter.style.haveILetI false in
set_option backward.isDefEq.respectTransparency false in
/-- The smooth frozen Temple triple admitted to the native H¹ graph. -/
def raw5 :
    letI : RiemannianBundle (fun p : Space => TangentSpace PlaneModel p) := gR
    letI : IsContMDiffRiemannianBundle PlaneModel ω ThinPartFermi.Plane
      (fun p : Space => TangentSpace PlaneModel p) := reg
    letI : IsContMDiffRiemannianBundle PlaneModel 1 ThinPartFermi.Plane
      (fun p : Space => TangentSpace PlaneModel p) := IsContMDiffRiemannianBundle.of_le (n := ω) (by simp)
    Fin 3 → H := by
  letI : RiemannianBundle (fun p : Space => TangentSpace PlaneModel p) := gR
  letI : IsContMDiffRiemannianBundle PlaneModel ω ThinPartFermi.Plane
      (fun p : Space => TangentSpace PlaneModel p) := reg
  letI : IsContMDiffRiemannianBundle PlaneModel 1 ThinPartFermi.Plane
    (fun p : Space => TangentSpace PlaneModel p) := IsContMDiffRiemannianBundle.of_le (n := ω) (by simp)
  exact Classical.choose templeTrial

set_option autoImplicit false in
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 16384 in
set_option linter.style.haveILetI false in
set_option backward.isDefEq.respectTransparency false in
/-- The lift has the literal Temple values almost everywhere. -/
theorem raw5_value :
    letI : RiemannianBundle (fun p : Space => TangentSpace PlaneModel p) := gR
    letI : IsContMDiffRiemannianBundle PlaneModel ω ThinPartFermi.Plane
      (fun p : Space => TangentSpace PlaneModel p) := reg
    letI : IsContMDiffRiemannianBundle PlaneModel 1 ThinPartFermi.Plane
      (fun p : Space => TangentSpace PlaneModel p) := IsContMDiffRiemannianBundle.of_le (n := ω) (by simp)
    ∀ i : Fin 3, ∀ᵐ p ∂vol, val (raw5 G A i) p = templeComponent i p := by
  letI : RiemannianBundle (fun p : Space => TangentSpace PlaneModel p) := gR
  letI : IsContMDiffRiemannianBundle PlaneModel ω ThinPartFermi.Plane
      (fun p : Space => TangentSpace PlaneModel p) := reg
  letI : IsContMDiffRiemannianBundle PlaneModel 1 ThinPartFermi.Plane
    (fun p : Space => TangentSpace PlaneModel p) := IsContMDiffRiemannianBundle.of_le (n := ω) (by simp)
  exact (Classical.choose_spec templeTrial).1

end Bolza.NativeMemberUnionTemple

namespace Bolza.NativeTempleTable

set_option maxHeartbeats 4000000
set_option maxRecDepth 32768
set_option backward.isDefEq.respectTransparency false

/-- Component 0 of the frozen table at `infinity`. Only the terms with b = c = 0 survive. -/
theorem temple_component_infinity :
    T3NativeTrialLaws.component (Finset.univ : Finset (Fin 16)) ThinPartVertexNamedTrial.realCoef
      ThinPartVertexNamedTrial.a ThinPartVertexNamedTrial.b ThinPartVertexNamedTrial.c
      ThinPartVertexNamedTrial.d 0 GluedCurve.infinity = 15234062144363077/18014398509481984 := by
  have hs : (SphereMarking.surface GluedCurve.infinity : SphereMarking.Ambient) = -SphereMarking.axis 2 :=
    SphereMarking.surface_infinity
  have h0 : (SphereMarking.surface GluedCurve.infinity : SphereMarking.Ambient) 0 = 0 := by
    rw [hs]; simp [SphereMarking.axis, PiLp.single_apply, Pi.single_apply]
  have h1 : (SphereMarking.surface GluedCurve.infinity : SphereMarking.Ambient) 1 = 0 := by
    rw [hs]; simp [SphereMarking.axis, PiLp.single_apply, Pi.single_apply]
  have h2 : (SphereMarking.surface GluedCurve.infinity : SphereMarking.Ambient) 2 = -1 := by
    rw [hs]; simp [SphereMarking.axis, PiLp.single_apply, Pi.single_apply]
  simp only [T3NativeTrialLaws.component, EquivariantTrial.trial, EquivariantTrial.basis,
    EquivariantTrial.component, SphereGeneratorAction.coordinates]
  simp [h0, h1, h2, Fin.sum_univ_succ, ThinPartVertexNamedTrial.realCoef,
    ThinPartVertexNamedTrial.a, ThinPartVertexNamedTrial.b, ThinPartVertexNamedTrial.c,
    ThinPartVertexNamedTrial.d]
  norm_num

theorem temple_hp0 :
    T3NativeTrialLaws.component (Finset.univ : Finset (Fin 16)) ThinPartVertexNamedTrial.realCoef
      ThinPartVertexNamedTrial.a ThinPartVertexNamedTrial.b ThinPartVertexNamedTrial.c
      ThinPartVertexNamedTrial.d 0 GluedCurve.infinity ≠ 0 := by
  rw [temple_component_infinity]; norm_num

end Bolza.NativeTempleTable
