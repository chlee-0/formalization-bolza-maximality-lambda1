/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.SpectralTrace.NativeCountedSpectrumSource
public import Bolza.T3NativeTrialLaws
import Bolza.ThinPartSourceThin

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Bolza.Ac0060SpectralMultiplicityProof.Native

open Bundle GluedCurve MeasureTheory GeneratorTransport
open scoped ContDiff ENNReal InnerProductSpace Manifold UpperHalfPlane

attribute [local instance] T3AxialBaseline.sourcePseudoMetric
  T3AxialBaseline.sourceCharts T3AxialBaseline.sourceManifold

local instance nativeCompact : CompactSpace Space := CurveAtlas.topology_model.1
local notation "P" => 𝓘(ℝ, ThinPartFermi.Plane)

variable (G : WPNativeBolzaEvaluation.Geometry) (A : ThinPartAmbientL2.Cover G.group G.disjoint)

local notation "gR" => LocalMaximalityModelMetric.bundle (gC := G.metric)
local notation "HG" => LocalMaximalityCurveDensityRegularity.cover_isometry
  G.metric G.projection G.localDiffeo G.pullback
local notation "ha" => ThinPartIsometryAnalytic.groups_analytic G.group
local notation "U" => ThinPartSourceVolume.scalarL2Equiv G.group G.disjoint G.projection
  G.quotient G.projection_eq G.localDiffeo HG

/-- The native analytic cover supplies the metric regularity needed by the source form laws. -/
theorem metricC1 :
    letI := gR
    IsContMDiffRiemannianBundle P 1 ThinPartFermi.Plane (fun p : Space => TangentSpace P p) := by
  letI := gR
  letI nativeAnalytic : IsContMDiffRiemannianBundle P ω ThinPartFermi.Plane
      (fun p : Space => TangentSpace P p) :=
    ThinPartSourceMetricRegularity.source_analytic_bundle G.projection G.localDiffeo HG
      (T3NativeWPCover.surjective G)
  exact IsContMDiffRiemannianBundle.of_le (n := ω) (by simp)

abbrev volume : Measure Space :=
  letI := gR
  ThinPartSourceVolume.metricVolume G.group G.disjoint G.quotient

abbrev Ltwo := Lp ℝ 2 (volume G)

abbrev Hone :=
  letI := gR
  ThinPartSourceH1.ScalarH1 G.group G.disjoint G.projection G.quotient
    G.projection_eq G.localDiffeo HG A

abbrev value : Hone G A →ₗ[ℝ] Ltwo G :=
  letI := gR
  LocalMaximalitySourceRayleigh.valueLinear G.group G.disjoint G.projection G.quotient
    G.projection_eq G.localDiffeo HG A

/-- The linear inclusion and the scalar source value read the same full H¹ element. -/
theorem value_eq_source (u : Hone G A) :
    letI := gR
    value G A u = ThinPartSourceH1.value G.group G.disjoint G.projection G.quotient
      G.projection_eq G.localDiffeo HG A u := by
  letI := gR
  let D := ThinPartSourceH1.valueDomain G.group G.disjoint G.projection G.quotient
    G.projection_eq G.localDiffeo HG A
  let x : D := u
  change D.subtype x = x.val
  exact Submodule.subtype_apply x

abbrev energy : Hone G A →ₗ[ℝ] Hone G A →ₗ[ℝ] ℝ :=
  letI := gR
  LocalMaximalitySourceRayleigh.energyForm G.group G.disjoint G.projection G.quotient
    G.projection_eq G.localDiffeo HG A

abbrev resolvent : Ltwo G →L[ℝ] Ltwo G :=
  letI := gR
  ThinPartSourceOperator.resolvent G.group G.disjoint G.projection G.quotient
    G.projection_eq G.localDiffeo HG A

abbrev eigenspace (v : ℝ) : Submodule ℝ (Ltwo G) :=
  letI := gR
  ThinPartSourceOperator.eigenspace G.group G.disjoint G.projection G.quotient
    G.projection_eq G.localDiffeo HG A v

theorem eigenspace_eq_shift (v : ℝ) (hv : 0 ≤ v) :
    eigenspace G A v = Module.End.eigenspace (resolvent G A).toLinearMap (v + 1)⁻¹ := by
  letI := gR
  ext x
  change U x ∈ ThinPartAmbientEigenspaces.eigenspace A ha v ↔ _
  rw [SpectralTrace.NativeCountedSpectrumWeak.eigenspace_eq_resolvent_eigenspace A ha v hv,
    Module.End.mem_eigenspace_iff, Module.End.mem_eigenspace_iff]
  change ThinPartAmbientResolvent.resolvent A ha (U x) = (v + 1)⁻¹ • U x ↔
    resolvent G A x = (v + 1)⁻¹ • x
  rw [← ThinPartSourceOperator.resolvent_intertwine G.group G.disjoint G.projection G.quotient
    G.projection_eq G.localDiffeo HG A, ← map_smul U]
  exact (U).injective.eq_iff

theorem resolvent_symmetric : (resolvent G A).IsSymmetric := by
  letI := gR
  exact ThinPartSourceOperator.resolvent_symmetric G.group G.disjoint G.projection G.quotient
    G.projection_eq G.localDiffeo HG A

set_option maxHeartbeats 600000 in
theorem energy_symmetric (u v : Hone G A) : energy G A u v = energy G A v u := by
  letI := gR
  letI nativeC1 := metricC1 G
  exact LocalMaximalitySourceRayleigh.energy_symmetric G.group G.disjoint G.projection G.quotient
    G.projection_eq G.localDiffeo HG A u v

set_option maxHeartbeats 600000 in
theorem energy_nonneg (u : Hone G A) : 0 ≤ energy G A u u := by
  letI := gR
  letI nativeC1 := metricC1 G
  exact LocalMaximalitySourceRayleigh.energy_nonneg G.group G.disjoint G.projection G.quotient
    G.projection_eq G.localDiffeo HG A u

set_option maxHeartbeats 600000 in
private theorem energy_eq_dirichlet (u v : Hone G A) :
    letI := gR
    energy G A u v = ThinPartSourceOperator.dirichlet G.group G.disjoint G.projection G.quotient
      G.projection_eq G.localDiffeo HG A u v := by
  letI := gR
  letI nativeC1 := metricC1 G
  exact LocalMaximalitySourceRayleigh.energy_apply G.group G.disjoint G.projection G.quotient
    G.projection_eq G.localDiffeo HG A u v

set_option maxHeartbeats 600000 in
private theorem inner_zero_of_constant (x f : Ltwo G) (hf : (∫ p, f p ∂volume G) = 0) :
    letI := gR
    letI : CompactSpace (ThinPartEmbeddedCollar.Ambient G.group) := G.quotient.symm.compactSpace
    letI := ThinPartUniformizingAction.finite_volume G.group G.disjoint ha
    U x ∈ Submodule.span ℝ {ThinPartAmbientCentering.constantValue (h := G.disjoint) 1} →
      inner ℝ x f = 0 := by
  letI := gR
  letI nativeAmbientCompact : CompactSpace (ThinPartEmbeddedCollar.Ambient G.group) :=
    G.quotient.symm.compactSpace
  letI nativeAmbientFinite := ThinPartUniformizingAction.finite_volume G.group G.disjoint ha
  intro hx
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hx
  rw [← (U).inner_map_map x f, ← hc, real_inner_smul_left]
  have hconstant :
      inner ℝ (ThinPartAmbientCentering.constantValue (h := G.disjoint) 1) (U f) =
        ∫ p, f p ∂volume G := by
    change _ = ∫ p, f p ∂ThinPartSourceVolume.metricVolume G.group G.disjoint G.quotient
    rw [← ThinPartSourceThin.integral_pull G.group G.disjoint G.projection G.quotient
      G.projection_eq G.localDiffeo HG f, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [ThinPartAmbientCentering.constantValue_ae (h := G.disjoint) 1] with p hp
    rw [hp]
    simp
  rw [hconstant, hf, mul_zero]

set_option maxHeartbeats 800000 in
/-- Read the actual ordered weak spectrum in the form used for the projection argument. -/
theorem exists_basis :
    ∃ (b : HilbertBasis ℕ ℝ (Ltwo G)) (e : ℕ → ℝ) (w : ℕ → Hone G A),
      Monotone e ∧ e 0 = 0 ∧ 0 < e 1 ∧
      (∀ n, resolvent G A (b n) = (e n + 1)⁻¹ • b n) ∧
      (∀ n, value G A (w n) = b n) ∧
      (∀ n v, energy G A (w n) v = e n * inner ℝ (b n) (value G A v)) ∧
      (∀ f : Ltwo G, (∫ p, f p ∂volume G) = 0 → inner ℝ (b 0) f = 0) ∧
      ∀ nu : ℝ, Module.finrank ℝ (eigenspace G A nu) = {n | e n = nu}.ncard := by
  letI := gR
  letI nativeAmbientCompact : CompactSpace (ThinPartEmbeddedCollar.Ambient G.group) :=
    G.quotient.symm.compactSpace
  letI nativeAmbientFinite := ThinPartUniformizingAction.finite_volume G.group G.disjoint ha
  obtain ⟨b, e, w, hm, _, hzero, hconst, hpos, hb, hw, hweak, hcount⟩ :=
    SpectralTrace.NativeCountedSpectrumSource.exists_source_counted_weak_spectrum G.group G.disjoint
      G.projection G.quotient G.projection_eq G.localDiffeo HG A
  refine ⟨b, e, w, hm, hzero, hpos 0, hb, hw, ?_,
    fun f hf => inner_zero_of_constant G (b 0) f hf hconst, hcount⟩
  intro n v
  rw [energy_eq_dirichlet G A (w n) v, value_eq_source G A v, hweak n v, real_inner_smul_left]

local notation "F" => T3NativeGeneratorAction.realGenerator G
local notation "hF" => T3NativeWPGenerators.metric G

/-- The three selected actual lifts act by pullback on the original native volume. -/
def pullback (k : Generator) : Ltwo G ≃ₗᵢ[ℝ] Ltwo G :=
  letI := gR
  letI nativeC1 := metricC1 G
  ThinPartSourceEquivariance.scalarEquiv G.group G.disjoint G.projection G.quotient
    G.projection_eq G.localDiffeo HG (F k) (hF k)

set_option maxHeartbeats 600000 in
theorem pullback_ae (k : Generator) (x : Ltwo G) :
    (fun p => pullback G k x p) =ᵐ[volume G] fun p => x (k.homeomorph p) := by
  letI := gR
  letI nativeC1 := metricC1 G
  have he : pullback G k x = ThinPartSourceSymmetry.scalarPull G.group G.disjoint G.projection
      G.quotient G.projection_eq G.localDiffeo HG (F k) (hF k) x :=
    ThinPartSourceEquivariance.scalarEquiv_apply G.group G.disjoint G.projection G.quotient
      G.projection_eq G.localDiffeo HG (F k) (hF k) x
  rw [he]
  exact ThinPartSourceSymmetry.scalarPull_ae G.group G.disjoint G.projection G.quotient
    G.projection_eq G.localDiffeo HG (F k) (hF k) x

set_option maxHeartbeats 600000 in
theorem pullback_resolvent (k : Generator) (x : Ltwo G) :
    resolvent G A (pullback G k x) = pullback G k (resolvent G A x) := by
  letI := gR
  letI nativeC1 := metricC1 G
  have he (y : Ltwo G) :
      pullback G k y = ThinPartSourceSymmetry.scalarPull G.group G.disjoint G.projection
        G.quotient G.projection_eq G.localDiffeo HG (F k) (hF k) y :=
    ThinPartSourceEquivariance.scalarEquiv_apply G.group G.disjoint G.projection G.quotient
      G.projection_eq G.localDiffeo HG (F k) (hF k) y
  simp only [he]
  exact ThinPartSourceEquivariance.resolvent_pull G.group G.disjoint G.projection G.quotient
    G.projection_eq G.localDiffeo HG (F k) (hF k) A x

theorem pullback_negation_sq_ae (x : Ltwo G) :
    (fun p => pullback G .negation (pullback G .negation x) p) =ᵐ[volume G]
      fun p => x (GlobalReciprocal.hyperelliptic p) := by
  have hmp := T3NativeTrialLaws.generator_measurePreserving G .negation
  filter_upwards [pullback_ae G .negation (pullback G .negation x),
    hmp.quasiMeasurePreserving.ae (pullback_ae G .negation x)] with p h₁ h₂
  exact h₁.trans (h₂.trans (congrArg (fun y => x y) (GlobalNegation.square p)))

end Bolza.Ac0060SpectralMultiplicityProof.Native
