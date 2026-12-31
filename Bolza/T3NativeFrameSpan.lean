/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.T3NativeTrialProjectionCore

/-! Expansion of one native first eigenframe in another, given the eigenspace dimension. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option Elab.async false
set_option maxRecDepth 32768
set_option backward.isDefEq.respectTransparency true
namespace Bolza.T3NativeFrameChange
attribute [local irreducible] LocalMaximalityCurveMetric.bundle
open Bundle GluedCurve ThinPartFermi
open scoped Manifold ContDiff BigOperators InnerProductSpace
local notation "P" => 𝓘(ℝ,Plane)

attribute [local instance] T3AxialBaseline.sourcePseudoMetric T3AxialBaseline.sourceCharts
  T3AxialBaseline.sourceManifold
variable (G : WPNativeBolzaEvaluation.Geometry)
  (A : ThinPartAmbientL2.Cover G.group G.disjoint)
local notation "gR" => LocalMaximalityModelMetric.bundle (gC:=G.metric)
local notation "HG" => LocalMaximalityCurveDensityRegularity.cover_isometry
  G.metric G.projection G.localDiffeo G.pullback
local notation "H0" => ThinPartSourceH1.ScalarH1 G.group G.disjoint G.projection G.quotient
  G.projection_eq G.localDiffeo HG A
local notation "M0n" => LocalMaximalitySourceRayleigh.massForm G.group G.disjoint
  G.projection G.quotient G.projection_eq G.localDiffeo HG A
local notation "sv" => ThinPartSourceH1.value G.group G.disjoint G.projection G.quotient
  G.projection_eq G.localDiffeo HG A

set_option backward.isDefEq.respectTransparency false in
/-- Two M0n-orthonormal frames of the actual eigenspace: each is the M0n-expansion of
the other, exactly in the source H1 space. -/
theorem native_span_of_finrank
    (hdim : Module.finrank ℝ (BolzaSpectralInput.eigenspace G A) = 3) :
    letI : RiemannianBundle (fun p : Space => TangentSpace P p) := gR
    letI : IsContMDiffRiemannianBundle P ω Plane (fun p : Space => TangentSpace P p) :=
      ThinPartSourceMetricRegularity.source_analytic_bundle G.projection G.localDiffeo HG
        (LocalMaximalityCurveDensityTransport.sourceCover_surjective G.group G.projection
          G.quotient G.projection_eq)
    letI : IsContMDiffRiemannianBundle P 1 Plane (fun p : Space => TangentSpace P p) :=
      IsContMDiffRiemannianBundle.of_le (n:=ω) (by simp)
    ∀ E F : Fin 3 → H0, (∀ i, sv (E i) ∈ BolzaSpectralInput.eigenspace G A) →
      (∀ i k, M0n (E i) (E k) = if i = k then 1 else 0) →
      (∀ j, sv (F j) ∈ BolzaSpectralInput.eigenspace G A) →
      (∀ j l, M0n (F j) (F l) = if j = l then 1 else 0) →
      ∀ i, E i = ∑ j, M0n (F j) (E i) • F j := by
  letI : RiemannianBundle (fun p : Space => TangentSpace P p) := gR
  letI : IsContMDiffRiemannianBundle P ω Plane (fun p : Space => TangentSpace P p) :=
    ThinPartSourceMetricRegularity.source_analytic_bundle G.projection G.localDiffeo HG
      (LocalMaximalityCurveDensityTransport.sourceCover_surjective G.group G.projection
        G.quotient G.projection_eq)
  letI : IsContMDiffRiemannianBundle P 1 Plane (fun p : Space => TangentSpace P p) :=
    IsContMDiffRiemannianBundle.of_le (n:=ω) (by simp)
  intro E F hE hEo hF hFo i
  have hM : ∀ v w : H0, M0n v w = inner ℝ (sv v) (sv w) := by
    intro v w
    first
      | rfl
      | simp [LocalMaximalitySourceRayleigh.massForm, LocalMaximalitySourceRayleigh.valueLinear,
          ThinPartSourceH1.value]
  have hsym : ∀ v w : H0, M0n v w = M0n w v := fun v w => by
    rw [hM, hM, real_inner_comm]
  set r : H0 := E i - ∑ j, M0n (F j) (E i) • F j with hr
  have hrF : ∀ k, M0n (F k) r = 0 := by
    intro k
    rw [hr]
    simp only [map_sub, map_sum, map_smul, smul_eq_mul, hFo, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, sub_self]
  have horth := T3NativeTrialProjection.frame_orth_of_finrank G A hdim F hF hFo r hrF
  have hrE : M0n r (E i) = 0 := by
    rw [hM]
    exact Submodule.inner_left_of_mem_orthogonal (hE i) horth
  have hrr : M0n r r = 0 := by
    have h : M0n r r = M0n r (E i) - ∑ j, M0n (F j) (E i) * M0n r (F j) := by
      have h1 : M0n r r = M0n r (E i - ∑ j, M0n (F j) (E i) • F j) := by rw [← hr]
      rw [h1, map_sub, map_sum]
      simp only [map_smul, smul_eq_mul]
    have hz : ∑ j, M0n (F j) (E i) * M0n r (F j) = 0 :=
      Finset.sum_eq_zero fun j _ => by rw [hsym r (F j), hrF j, mul_zero]
    rw [h, hrE, hz, sub_zero]
  have hv : sv r = 0 := by
    rw [hM] at hrr
    exact inner_self_eq_zero.mp hrr
  have hr0 : r = 0 := by
    apply Subtype.ext
    first
      | exact hv
      | simpa [ThinPartSourceH1.value] using hv
  exact sub_eq_zero.mp hr0

end Bolza.T3NativeFrameChange
