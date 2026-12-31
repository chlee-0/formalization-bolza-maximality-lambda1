/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.T3NativeGeneratorActionBase
public import Bolza.T3NativeCharacterIdentity
public import Bolza.EquivariantEnergy
public import Bolza.LocalMaximalitySourceSmoothH1

/-! Generator laws of the actual equivariant trial triple in the full H1 space.

* `component`: component n of `EquivariantTrial.trial s coef a b c d` (the literal axial
  polynomial and branch-factor terms; coefficients arbitrary).
* `component_smooth`: each component is smooth on the real-plane atlas
  (`EquivariantEnergy.smooth_values`, model change `ThinPartRealModel.scalar_analytic`).
* `component_reciprocal`, `component_negation`, `component_cycle`: the pointwise laws
  `component n ∘ reciprocal = turnX n n * component n`,
  `component n ∘ negation = turnZ n n * component n`,
  `component n ∘ cycle = component (cyc n)` (from `EquivariantTrial.generator_action`).
* `generator_measurePreserving`: every actual generator preserves the native volume
  (derived from the native lift; no premise).
* `native_trial_laws`: on the SAME G, there are full-H1 elements T n with
  `value (T n) =ᵐ component n`, and T satisfies the three a.e. laws that
  `T3NativeGeneratorAction.native_character_frame_actual` requires.
* `sign_orth`, `turn_separate` (form level): opposite characters force orthogonality;
  turnX or turnZ separates every pair of distinct indices.
* `native_trial_gram`: the same T are M0n-orthogonal, have equal M0n norms (cycle) and are
  mean zero (`M0n one0 (T i) = ∫ value (T i) = 0`, change of variables under a generator
  with character -1).

Not treated: nonzero mass of the components, the normalization, and the energy bound
`∑ D0n ≤ 3U` of the normalized triple; the choice of coefficients; the antipodal map; the Beltrami
actions; family, WP coverage, radius and local maximality. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768
set_option backward.isDefEq.respectTransparency false
namespace Bolza.T3NativeTrialLaws
open Set Topology Filter Bundle MeasureTheory
open scoped Manifold ContDiff UpperHalfPlane ENNReal InnerProductSpace
open GluedCurve ThinPartFermi GeneratorTransport

attribute [local instance] T3AxialBaseline.sourcePseudoMetric
  T3AxialBaseline.sourceCharts T3AxialBaseline.sourceManifold
local notation "P" => 𝓘(ℝ,ThinPartFermi.Plane)

section Trial
variable {J : Type*} (s : Finset J) (coef : J → ℝ) (a b : J → ℕ) (c d : J → Fin 2)

/-- Component n of the actual equivariant trial triple. -/
def component (n : Fin 3) (p : Space) : ℝ := EquivariantTrial.trial s coef a b c d p n

theorem component_smooth (n : Fin 3) :
    ContMDiff P 𝓘(ℝ,ℝ) ∞ (component s coef a b c d n) := by
  have h := EquivariantEnergy.smooth_values s coef a b c d (EquivariantEnergy.column n)
  have he : EquivariantEnergy.values s coef a b c d (EquivariantEnergy.column n) =
      component s coef a b c d n :=
    funext fun p => EquivariantEnergy.column_value s coef a b c d n p
  rw [he] at h
  exact (ThinPartRealModel.scalar_analytic _ h).of_le le_top

theorem component_reciprocal (n : Fin 3) (p : Space) :
    component s coef a b c d n (Generator.reciprocal.homeomorph p) =
      Octahedral.turnX n n * component s coef a b c d n p := by
  unfold component
  rw [EquivariantTrial.generator_action]
  fin_cases n <;>
    simp [SphereGeneratorAction.matrix, Octahedral.turnX, Matrix.mulVec, dotProduct,
      Fin.sum_univ_succ]

theorem component_negation (n : Fin 3) (p : Space) :
    component s coef a b c d n (Generator.negation.homeomorph p) =
      Octahedral.turnZ n n * component s coef a b c d n p := by
  unfold component
  rw [EquivariantTrial.generator_action]
  fin_cases n <;>
    simp [SphereGeneratorAction.matrix, Octahedral.turnZ, Matrix.mulVec, dotProduct,
      Fin.sum_univ_succ]

theorem component_cycle (n : Fin 3) (p : Space) :
    component s coef a b c d n (Generator.cycle.homeomorph p) =
      component s coef a b c d (T3NativeCharacterIdentity.cyc n) p := by
  unfold component
  rw [EquivariantTrial.generator_action]
  fin_cases n <;>
    simp [SphereGeneratorAction.matrix, Octahedral.cycle, T3NativeCharacterIdentity.cyc,
      Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

end Trial

section Form
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Opposite characters of an M-preserving map force M-orthogonality. -/
theorem sign_orth (M : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (R : V →ₗ[ℝ] V)
    (hRM : ∀ u v, M (R u) (R v) = M u v) (x y : V) (a b : ℝ)
    (hx : R x = a • x) (hy : R y = b • y) (hab : a * b = -1) : M x y = 0 := by
  have h := hRM x y
  have e : M (a • x) (b • y) = (a * b) * M x y := by
    rw [LinearMap.map_smul₂, smul_eq_mul, map_smul, smul_eq_mul]
    ring
  rw [hx, hy, e, hab] at h
  linarith

/-- The two half-turn characters separate every pair of distinct indices. -/
theorem turn_separate (i j : Fin 3) (hij : i ≠ j) :
    Octahedral.turnX i i * Octahedral.turnX j j = -1 ∨
      Octahedral.turnZ i i * Octahedral.turnZ j j = -1 := by
  fin_cases i <;> fin_cases j <;> simp_all [Octahedral.turnX, Octahedral.turnZ]

end Form

section Native
variable (G : WPNativeBolzaEvaluation.Geometry)
  (A : ThinPartAmbientL2.Cover G.group G.disjoint)
local notation "gR" => LocalMaximalityModelMetric.bundle (gC:=G.metric)
local notation "HG" => LocalMaximalityCurveDensityRegularity.cover_isometry
  G.metric G.projection G.localDiffeo G.pullback
local notation "μN" => ThinPartSourceVolume.metricVolume G.group G.disjoint G.quotient
local notation "H0" => ThinPartSourceH1.ScalarH1 G.group G.disjoint G.projection G.quotient
  G.projection_eq G.localDiffeo HG A
local notation "sv" => ThinPartSourceH1.value G.group G.disjoint G.projection G.quotient
  G.projection_eq G.localDiffeo HG A
local notation "M0n" => LocalMaximalitySourceRayleigh.massForm G.group G.disjoint
  G.projection G.quotient G.projection_eq G.localDiffeo HG A
local notation "one0" => LocalMaximalitySourceRayleigh.one G.group G.disjoint
  G.projection G.quotient G.projection_eq G.localDiffeo HG A

/-- Every actual generator preserves the native volume. -/
theorem generator_measurePreserving (k : Generator) :
    letI : RiemannianBundle (fun p : Space => TangentSpace P p) := gR
    MeasurePreserving (k.homeomorph : Space → Space) μN μN := by
  letI : RiemannianBundle (fun p : Space => TangentSpace P p) := gR
  exact ThinPartSourceSymmetry.measurePreserving G.group G.disjoint G.projection G.quotient
    G.projection_eq G.localDiffeo HG (T3NativeGeneratorAction.realGenerator G k)
    (fun p v w => T3NativeWPGenerators.metric G k p v w)

/-- The actual trial components in the full H1 space, with the three a.e. generator laws. -/
theorem native_trial_laws {J : Type*} (s : Finset J) (coef : J → ℝ) (a b : J → ℕ)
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
      (∀ i, (fun p => (sv (T i) : Space → ℝ) (Generator.reciprocal.homeomorph p)) =ᵐ[μN]
        fun p => Octahedral.turnX i i * (sv (T i) : Space → ℝ) p) ∧
      (∀ i, (fun p => (sv (T i) : Space → ℝ) (Generator.negation.homeomorph p)) =ᵐ[μN]
        fun p => Octahedral.turnZ i i * (sv (T i) : Space → ℝ) p) ∧
      (∀ i, (fun p => (sv (T i) : Space → ℝ) (Generator.cycle.homeomorph p)) =ᵐ[μN]
        fun p => (sv (T (T3NativeCharacterIdentity.cyc i)) : Space → ℝ) p) := by
  letI : RiemannianBundle (fun p : Space => TangentSpace P p) := gR
  letI : IsContMDiffRiemannianBundle P ω Plane (fun p : Space => TangentSpace P p) :=
    ThinPartSourceMetricRegularity.source_analytic_bundle G.projection G.localDiffeo HG
      (LocalMaximalityCurveDensityTransport.sourceCover_surjective G.group G.projection
        G.quotient G.projection_eq)
  letI : IsContMDiffRiemannianBundle P 1 Plane (fun p : Space => TangentSpace P p) :=
    IsContMDiffRiemannianBundle.of_le (n:=ω) (by simp)
  have hadm := fun n : Fin 3 => LocalMaximalitySourceSmoothH1.smooth_admission G.group
    G.disjoint G.projection G.quotient G.projection_eq G.localDiffeo HG A
    (component s coef a b c d n) (component_smooth s coef a b c d n)
  choose T hT using hadm
  have hmpk : ∀ k : Generator, MeasurePreserving (k.homeomorph : Space → Space) μN μN :=
    fun k => generator_measurePreserving G k
  refine ⟨T, hT, fun i => ?_, fun i => ?_, fun i => ?_⟩
  · filter_upwards [Filter.Tendsto.eventually
      (hmpk Generator.reciprocal).quasiMeasurePreserving.tendsto_ae (hT i), hT i] with p e1 e2
    have e1' : (sv (T i) : Space → ℝ) (Generator.reciprocal.homeomorph p) =
        component s coef a b c d i (Generator.reciprocal.homeomorph p) := e1
    rw [e1', component_reciprocal, e2]
  · filter_upwards [Filter.Tendsto.eventually
      (hmpk Generator.negation).quasiMeasurePreserving.tendsto_ae (hT i), hT i] with p e1 e2
    have e1' : (sv (T i) : Space → ℝ) (Generator.negation.homeomorph p) =
        component s coef a b c d i (Generator.negation.homeomorph p) := e1
    rw [e1', component_negation, e2]
  · filter_upwards [Filter.Tendsto.eventually
      (hmpk Generator.cycle).quasiMeasurePreserving.tendsto_ae (hT i), hT (T3NativeCharacterIdentity.cyc i)]
      with p e1 e2
    have e1' : (sv (T i) : Space → ℝ) (Generator.cycle.homeomorph p) =
        component s coef a b c d i (Generator.cycle.homeomorph p) := e1
    rw [e1', component_cycle, e2]

/-- The generator laws force M0n-orthogonality, equal M0n norms and mean zero of the
actual trial components. -/
theorem native_trial_gram {J : Type*} (s : Finset J) (coef : J → ℝ) (a b : J → ℕ)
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
      (∀ i, (fun p => (sv (T i) : Space → ℝ) (Generator.reciprocal.homeomorph p)) =ᵐ[μN]
        fun p => Octahedral.turnX i i * (sv (T i) : Space → ℝ) p) ∧
      (∀ i, (fun p => (sv (T i) : Space → ℝ) (Generator.negation.homeomorph p)) =ᵐ[μN]
        fun p => Octahedral.turnZ i i * (sv (T i) : Space → ℝ) p) ∧
      (∀ i, (fun p => (sv (T i) : Space → ℝ) (Generator.cycle.homeomorph p)) =ᵐ[μN]
        fun p => (sv (T (T3NativeCharacterIdentity.cyc i)) : Space → ℝ) p) ∧
      (∀ i j, i ≠ j → M0n (T i) (T j) = 0) ∧
      (∀ i, M0n (T i) (T i) = M0n (T 0) (T 0)) ∧
      (∀ i, M0n one0 (T i) = 0) := by
  letI : RiemannianBundle (fun p : Space => TangentSpace P p) := gR
  letI : IsContMDiffRiemannianBundle P ω Plane (fun p : Space => TangentSpace P p) :=
    ThinPartSourceMetricRegularity.source_analytic_bundle G.projection G.localDiffeo HG
      (LocalMaximalityCurveDensityTransport.sourceCover_surjective G.group G.projection
        G.quotient G.projection_eq)
  letI : IsContMDiffRiemannianBundle P 1 Plane (fun p : Space => TangentSpace P p) :=
    IsContMDiffRiemannianBundle.of_le (n:=ω) (by simp)
  obtain ⟨T, hT, hlX, hlZ, hlC⟩ := native_trial_laws G A s coef a b c d
  obtain ⟨RX, hXv, -, hXM, -⟩ := T3NativeGeneratorAction.generator_action G A .reciprocal
  obtain ⟨RZ, hZv, -, hZM, -⟩ := T3NativeGeneratorAction.generator_action G A .negation
  obtain ⟨RC, hCv, -, hCM, -⟩ := T3NativeGeneratorAction.generator_action G A .cycle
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
  have dg : ∀ i, M0n (T (T3NativeCharacterIdentity.cyc i)) (T (T3NativeCharacterIdentity.cyc i)) =
      M0n (T i) (T i) := fun i => by rw [← lC i, hCM]
  have hint : ∀ (k : Generator) (f : Space → ℝ) (r : ℝ), r = -1 →
      ((fun p => f (k.homeomorph p)) =ᵐ[μN] fun p => r * f p) → ∫ p, f p ∂μN = 0 := by
    intro k f r hr hf
    have hmpk : MeasurePreserving (k.homeomorph : Space → Space) μN μN :=
      generator_measurePreserving G k
    have h1 := hmpk.integral_comp k.homeomorph.measurableEmbedding f
    rw [integral_congr_ae hf, integral_const_mul, hr] at h1
    linarith
  refine ⟨T, hT, hlX, hlZ, hlC, fun i j hij => ?_, fun i => ?_, fun i => ?_⟩
  · rcases turn_separate i j hij with h | h
    · exact sign_orth M0n RX hXM (T i) (T j) _ _ (lX i) (lX j) h
    · exact sign_orth M0n RZ hZM (T i) (T j) _ _ (lZ i) (lZ j) h
  · fin_cases i
    · rfl
    · exact (dg 1).symm
    · exact (dg 2).symm.trans (dg 1).symm
  · rw [LocalMaximalitySourceRayleigh.mass_one]
    fin_cases i
    · exact hint .reciprocal _ _ (by simp [Octahedral.turnX]) (hlX 0)
    · exact hint .negation _ _ (by simp [Octahedral.turnZ]) (hlZ 1)
    · exact hint .reciprocal _ _ (by simp [Octahedral.turnX]) (hlX 2)

end Native

end Bolza.T3NativeTrialLaws

run_cmd do
  for n in [``Bolza.T3NativeTrialLaws.component,
      ``Bolza.T3NativeTrialLaws.component_smooth,
      ``Bolza.T3NativeTrialLaws.component_reciprocal,
      ``Bolza.T3NativeTrialLaws.component_negation,
      ``Bolza.T3NativeTrialLaws.component_cycle,
      ``Bolza.T3NativeTrialLaws.generator_measurePreserving,
      ``Bolza.T3NativeTrialLaws.native_trial_laws,
      ``Bolza.T3NativeTrialLaws.sign_orth,
      ``Bolza.T3NativeTrialLaws.turn_separate,
      ``Bolza.T3NativeTrialLaws.native_trial_gram] do
    let info ← Lean.getConstInfo n
    if info.type.hasSorry then Lean.throwError m!"{n}: recovery in TYPE"
    if let some value := info.value? then
      if value.hasSorry then Lean.throwError m!"{n}: recovery in VALUE"

#print axioms Bolza.T3NativeTrialLaws.component
#print axioms Bolza.T3NativeTrialLaws.component_smooth
#print axioms Bolza.T3NativeTrialLaws.component_reciprocal
#print axioms Bolza.T3NativeTrialLaws.component_negation
#print axioms Bolza.T3NativeTrialLaws.component_cycle
#print axioms Bolza.T3NativeTrialLaws.generator_measurePreserving
#print axioms Bolza.T3NativeTrialLaws.native_trial_laws
#print axioms Bolza.T3NativeTrialLaws.sign_orth
#print axioms Bolza.T3NativeTrialLaws.turn_separate
#print axioms Bolza.T3NativeTrialLaws.native_trial_gram
