/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.T3NativeTrialLaws
public import Bolza.LocalMaximalitySourceReferenceEnergy

/-! Normalized actual trial triple for the native character frame.

On the SAME G, native volume, full H1, D0n, M0n:
* `trial_integrals`: for a full-H1 element u with `value u =ᵐ component n`, D0n u u and
  M0n u u are the actual integrals of `LocalMaximalitySourceReferenceEnergy.reference_formula`
  (4‖coefficient‖² and component², over `realAtlasVolume G.metric`).
* `native_trial_hypotheses`: there are full-H1 elements T n with `value (T n) =ᵐ component n`,
  their D0n/M0n given by those integrals, and for EVERY U: if `m = M0n (T 0) (T 0) > 0` and
  `∑ D0n (T i) (T i) ≤ 3 U m`, then `trial i = (√m)⁻¹ • T i` is M0n-orthonormal, mean zero,
  has `∑ D0n (trial i) (trial i) ≤ 3 U`, and satisfies the three a.e. generator laws. These
  are exactly the trial hypotheses of `T3NativeGeneratorAction.native_character_frame_actual`.

Conditional only on the two scalar premises: positive mass of the chosen components and the
numerical energy bound (with `upper ≤ U ≤ 4` for the frame theorem). The coefficient choice,
those numerical values, the antipodal map, the Beltrami actions, β ≠ 0, the kernel inequality,
family, WP coverage, radius and local maximality are not treated. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768
set_option backward.isDefEq.respectTransparency false
namespace Bolza.T3NativeTrialFrame
open Set Topology Filter Bundle MeasureTheory
open scoped Manifold ContDiff UpperHalfPlane ENNReal InnerProductSpace
open GluedCurve ThinPartFermi GeneratorTransport T3NativeTrialLaws

attribute [local instance] T3AxialBaseline.sourcePseudoMetric
  T3AxialBaseline.sourceCharts T3AxialBaseline.sourceManifold
local notation "P" => 𝓘(ℝ,ThinPartFermi.Plane)

variable (G : WPNativeBolzaEvaluation.Geometry)
  (A : ThinPartAmbientL2.Cover G.group G.disjoint)
local notation "gR" => LocalMaximalityModelMetric.bundle (gC:=G.metric)
local notation "HG" => LocalMaximalityCurveDensityRegularity.cover_isometry
  G.metric G.projection G.localDiffeo G.pullback
local notation "μN" => ThinPartSourceVolume.metricVolume G.group G.disjoint G.quotient
local notation "νN" => LocalMaximalityCurveModelVolume.realAtlasVolume G.metric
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

/-- The actual energy and mass integrals of an admitted trial component. -/
theorem trial_integrals {J : Type*} (s : Finset J) (coef : J → ℝ) (a b : J → ℕ)
    (c d : J → Fin 2) (n : Fin 3) :
    letI : RiemannianBundle (fun p : Space => TangentSpace P p) := gR
    letI : IsContMDiffRiemannianBundle P ω Plane (fun p : Space => TangentSpace P p) :=
      ThinPartSourceMetricRegularity.source_analytic_bundle G.projection G.localDiffeo HG
        (LocalMaximalityCurveDensityTransport.sourceCover_surjective G.group G.projection
          G.quotient G.projection_eq)
    letI : IsContMDiffRiemannianBundle P 1 Plane (fun p : Space => TangentSpace P p) :=
      IsContMDiffRiemannianBundle.of_le (n:=ω) (by simp)
    ∀ u : H0, (∀ᵐ p ∂μN, (sv u : Space → ℝ) p = component s coef a b c d n p) →
      D0n u u = ∫ p, 4 * ‖SmoothFrame.coefficient (EquivariantEnergy.values s coef a b c d)
        (EquivariantEnergy.smooth_values s coef a b c d) MeasurableFrame.canonicalCover G.rho
        (EquivariantEnergy.column n) p‖ ^ 2 ∂νN ∧
      M0n u u = ∫ p, (component s coef a b c d n p) ^ 2 ∂νN := by
  letI : RiemannianBundle (fun p : Space => TangentSpace P p) := gR
  letI : IsContMDiffRiemannianBundle P ω Plane (fun p : Space => TangentSpace P p) :=
    ThinPartSourceMetricRegularity.source_analytic_bundle G.projection G.localDiffeo HG
      (LocalMaximalityCurveDensityTransport.sourceCover_surjective G.group G.projection
        G.quotient G.projection_eq)
  letI : IsContMDiffRiemannianBundle P 1 Plane (fun p : Space => TangentSpace P p) :=
    IsContMDiffRiemannianBundle.of_le (n:=ω) (by simp)
  intro u hu
  have hcol : ∀ p, EquivariantEnergy.values s coef a b c d (EquivariantEnergy.column n) p =
      component s coef a b c d n p := fun p =>
    EquivariantEnergy.column_value s coef a b c d n p
  have hu' : ∀ᵐ p ∂μN, u.val p =
      EquivariantEnergy.values s coef a b c d (EquivariantEnergy.column n) p := by
    filter_upwards [hu] with p hp
    rw [hcol]
    exact hp
  obtain ⟨hD, hM, -⟩ := LocalMaximalitySourceReferenceEnergy.reference_formula (g0 := G.metric)
    MeasurableFrame.canonicalCover G.rho G.compatible G.assembled G.group G.disjoint
    G.projection G.quotient G.projection_eq G.localDiffeo HG A
    (EquivariantEnergy.values s coef a b c d) (EquivariantEnergy.smooth_values s coef a b c d)
    (EquivariantEnergy.column n) u hu'
  refine ⟨hD, ?_⟩
  rw [hM]
  simp only [hcol]

/-- The normalized actual trial triple satisfies every trial hypothesis of
`T3NativeGeneratorAction.native_character_frame_actual`, given positive mass and the energy
bound. -/
theorem native_trial_hypotheses {J : Type*} (s : Finset J) (coef : J → ℝ) (a b : J → ℕ)
    (c d : J → Fin 2) :
    letI : RiemannianBundle (fun p : Space => TangentSpace P p) := gR
    letI : IsContMDiffRiemannianBundle P ω Plane (fun p : Space => TangentSpace P p) :=
      ThinPartSourceMetricRegularity.source_analytic_bundle G.projection G.localDiffeo HG
        (LocalMaximalityCurveDensityTransport.sourceCover_surjective G.group G.projection
          G.quotient G.projection_eq)
    letI : IsContMDiffRiemannianBundle P 1 Plane (fun p : Space => TangentSpace P p) :=
      IsContMDiffRiemannianBundle.of_le (n:=ω) (by simp)
    ∃ T : Fin 3 → H0,
      (∀ n, ∀ᵐ p ∂μN, (sv (T n) : Space → ℝ) p = component s coef a b c d n p) ∧
      (∀ n, D0n (T n) (T n) = ∫ p, 4 * ‖SmoothFrame.coefficient
          (EquivariantEnergy.values s coef a b c d)
          (EquivariantEnergy.smooth_values s coef a b c d) MeasurableFrame.canonicalCover G.rho
          (EquivariantEnergy.column n) p‖ ^ 2 ∂νN ∧
        M0n (T n) (T n) = ∫ p, (component s coef a b c d n p) ^ 2 ∂νN) ∧
      ∀ U : ℝ, 0 < M0n (T 0) (T 0) →
        ∑ i, D0n (T i) (T i) ≤ 3 * U * M0n (T 0) (T 0) →
        let trial : Fin 3 → H0 := fun i => (Real.sqrt (M0n (T 0) (T 0)))⁻¹ • T i
        (∀ i j, M0n (trial i) (trial j) = if i = j then 1 else 0) ∧
        (∀ i, M0n one0 (trial i) = 0) ∧
        ∑ i, D0n (trial i) (trial i) ≤ 3 * U ∧
        (∀ i, (fun p => (sv (trial i) : Space → ℝ) (Generator.reciprocal.homeomorph p)) =ᵐ[μN]
          fun p => Octahedral.turnX i i * (sv (trial i) : Space → ℝ) p) ∧
        (∀ i, (fun p => (sv (trial i) : Space → ℝ) (Generator.negation.homeomorph p)) =ᵐ[μN]
          fun p => Octahedral.turnZ i i * (sv (trial i) : Space → ℝ) p) ∧
        (∀ i, (fun p => (sv (trial i) : Space → ℝ) (Generator.cycle.homeomorph p)) =ᵐ[μN]
          fun p => (sv (trial (T3NativeCharacterIdentity.cyc i)) : Space → ℝ) p) := by
  letI : RiemannianBundle (fun p : Space => TangentSpace P p) := gR
  letI : IsContMDiffRiemannianBundle P ω Plane (fun p : Space => TangentSpace P p) :=
    ThinPartSourceMetricRegularity.source_analytic_bundle G.projection G.localDiffeo HG
      (LocalMaximalityCurveDensityTransport.sourceCover_surjective G.group G.projection
        G.quotient G.projection_eq)
  letI : IsContMDiffRiemannianBundle P 1 Plane (fun p : Space => TangentSpace P p) :=
    IsContMDiffRiemannianBundle.of_le (n:=ω) (by simp)
  obtain ⟨T, hT, hlX, hlZ, hlC, horth, hdiag, hmean⟩ :=
    native_trial_gram G A s coef a b c d
  obtain ⟨RX, hXv, -, -, -⟩ := T3NativeGeneratorAction.generator_action G A .reciprocal
  obtain ⟨RZ, hZv, -, -, -⟩ := T3NativeGeneratorAction.generator_action G A .negation
  obtain ⟨RC, hCv, -, -, -⟩ := T3NativeGeneratorAction.generator_action G A .cycle
  have lX : ∀ i, RX (T i) = Octahedral.turnX i i • T i := fun i =>
    T3NativeGeneratorAction.law_of_ae G.group G.disjoint G.projection G.quotient
      G.projection_eq G.localDiffeo HG A RX _ hXv (T i) (T i) _ (hlX i)
  have lZ : ∀ i, RZ (T i) = Octahedral.turnZ i i • T i := fun i =>
    T3NativeGeneratorAction.law_of_ae G.group G.disjoint G.projection G.quotient
      G.projection_eq G.localDiffeo HG A RZ _ hZv (T i) (T i) _ (hlZ i)
  have lC : ∀ i, RC (T i) = T (T3NativeCharacterIdentity.cyc i) := fun i => by
    have h1 := T3NativeGeneratorAction.law_of_ae G.group G.disjoint G.projection G.quotient
      G.projection_eq G.localDiffeo HG A RC _ hCv (T i) (T (T3NativeCharacterIdentity.cyc i)) 1
      ((hlC i).trans (Filter.Eventually.of_forall fun p => by simp))
    rw [h1, one_smul]
  refine ⟨T, hT, fun n => trial_integrals G A s coef a b c d n (T n) (hT n), ?_⟩
  intro U hm hE
  intro trial
  have hs : Real.sqrt (M0n (T 0) (T 0)) * Real.sqrt (M0n (T 0) (T 0)) = M0n (T 0) (T 0) :=
    Real.mul_self_sqrt hm.le
  have hcc : (Real.sqrt (M0n (T 0) (T 0)))⁻¹ * (Real.sqrt (M0n (T 0) (T 0)))⁻¹ *
      M0n (T 0) (T 0) = 1 := by
    rw [← mul_inv, hs, inv_mul_cancel₀ hm.ne']
  have hform : ∀ (B : H0 →ₗ[ℝ] H0 →ₗ[ℝ] ℝ) (r : ℝ) (x y : H0),
      B (r • x) (r • y) = r * r * B x y := by
    intro B r x y
    rw [LinearMap.map_smul₂, smul_eq_mul, map_smul, smul_eq_mul]
    ring
  refine ⟨fun i j => ?_, fun i => ?_, ?_, fun i => ?_, fun i => ?_, fun i => ?_⟩
  · show M0n ((Real.sqrt (M0n (T 0) (T 0)))⁻¹ • T i)
        ((Real.sqrt (M0n (T 0) (T 0)))⁻¹ • T j) = if i = j then 1 else 0
    rw [hform]
    by_cases hij : i = j
    · subst hij
      rw [if_pos rfl, hdiag i, hcc]
    · rw [if_neg hij, horth i j hij, mul_zero]
  · show M0n one0 ((Real.sqrt (M0n (T 0) (T 0)))⁻¹ • T i) = 0
    rw [map_smul, smul_eq_mul, hmean i, mul_zero]
  · have hsum : ∑ i, D0n (trial i) (trial i) =
        (Real.sqrt (M0n (T 0) (T 0)))⁻¹ * (Real.sqrt (M0n (T 0) (T 0)))⁻¹ *
          ∑ i, D0n (T i) (T i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      exact hform D0n _ (T i) (T i)
    rw [hsum]
    calc (Real.sqrt (M0n (T 0) (T 0)))⁻¹ * (Real.sqrt (M0n (T 0) (T 0)))⁻¹ *
          ∑ i, D0n (T i) (T i)
        ≤ (Real.sqrt (M0n (T 0) (T 0)))⁻¹ * (Real.sqrt (M0n (T 0) (T 0)))⁻¹ *
          (3 * U * M0n (T 0) (T 0)) :=
          mul_le_mul_of_nonneg_left hE (mul_self_nonneg _)
      _ = 3 * U * ((Real.sqrt (M0n (T 0) (T 0)))⁻¹ * (Real.sqrt (M0n (T 0) (T 0)))⁻¹ *
          M0n (T 0) (T 0)) := by ring
      _ = 3 * U := by rw [hcc, mul_one]
  · have hR : RX (trial i) = Octahedral.turnX i i • trial i := by
      show RX ((Real.sqrt (M0n (T 0) (T 0)))⁻¹ • T i) =
        Octahedral.turnX i i • ((Real.sqrt (M0n (T 0) (T 0)))⁻¹ • T i)
      rw [map_smul, lX i, smul_comm]
    exact T3NativeGeneratorAction.ae_of_law G.group G.disjoint G.projection G.quotient
      G.projection_eq G.localDiffeo HG A RX _ hXv (trial i) (trial i) _ hR
  · have hR : RZ (trial i) = Octahedral.turnZ i i • trial i := by
      show RZ ((Real.sqrt (M0n (T 0) (T 0)))⁻¹ • T i) =
        Octahedral.turnZ i i • ((Real.sqrt (M0n (T 0) (T 0)))⁻¹ • T i)
      rw [map_smul, lZ i, smul_comm]
    exact T3NativeGeneratorAction.ae_of_law G.group G.disjoint G.projection G.quotient
      G.projection_eq G.localDiffeo HG A RZ _ hZv (trial i) (trial i) _ hR
  · have hR : RC (trial i) = (1 : ℝ) • trial (T3NativeCharacterIdentity.cyc i) := by
      show RC ((Real.sqrt (M0n (T 0) (T 0)))⁻¹ • T i) =
        (1 : ℝ) • ((Real.sqrt (M0n (T 0) (T 0)))⁻¹ • T (T3NativeCharacterIdentity.cyc i))
      rw [map_smul, lC i, one_smul]
    exact (T3NativeGeneratorAction.ae_of_law G.group G.disjoint G.projection G.quotient
      G.projection_eq G.localDiffeo HG A RC _ hCv (trial i) _ _ hR).trans
        (Filter.Eventually.of_forall fun p => by simp)

end Bolza.T3NativeTrialFrame

run_cmd do
  for n in [``Bolza.T3NativeTrialFrame.trial_integrals,
      ``Bolza.T3NativeTrialFrame.native_trial_hypotheses] do
    let info ← Lean.getConstInfo n
    if info.type.hasSorry then Lean.throwError m!"{n}: recovery in TYPE"
    if let some value := info.value? then
      if value.hasSorry then Lean.throwError m!"{n}: recovery in VALUE"

#print axioms Bolza.T3NativeTrialFrame.trial_integrals
#print axioms Bolza.T3NativeTrialFrame.native_trial_hypotheses
