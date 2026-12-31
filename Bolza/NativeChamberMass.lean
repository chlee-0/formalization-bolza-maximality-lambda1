/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.NativeChamberLabels
public import Bolza.T3NativeTrialFrame
public import Bolza.T3NativeWPMeasure

/-! The actual summed trial mass `∑ₙ M0n (T n) (T n)` is 48 times one chamber integral.

On the SAME G, full actual H1 and native forms. For EVERY H1 triple T whose values are the
literal trial components a.e. (`sv (T n) =ᵐ component n`, as in
`T3NativeTrialFrame.native_trial_hypotheses`):

* `integral_chambers_le`, `source_integral_ge_48`: wall-free lower bounds
  `48 · ∫_{chamber} f ≤ ∫ f` for nonnegative invariant integrable f (disjoint open tiles only).
* `trial_mass_ge_48` (no null-wall premise):
  `48 · ∫_{chamber} ∑ₙ componentₙ² dνN ≤ ∑ₙ M0n (T n) (T n)`. This is the direction the Temple
  ratio needs for the mass in the denominator.
* `trial_mass_48`:
  `∑ₙ M0n (T n) (T n) = 48 · ∫_{chamber} ∑ₙ componentₙ² dνN`, where `νN` is the native real atlas
  volume of `T3NativeTrialFrame.trial_integrals` and the chamber is `{p | 0 < c₂ < c₁ < c₀}` in
  `SphereGeneratorAction.coordinates`.

Inputs: `T3NativeTrialFrame.trial_integrals` (M0n as a νN integral),
`T3NativeWPMeasure.native_volume` (νN = μN) and `finite_native_volume`, and
`NativeChamberLabels.mass_48` (48 actual measure-preserving label symmetries). Integrability
is derived (continuous density, compact curve, finite volume).

Conditional only on the explicit null-wall premises `μN {cᵢ = 0} = 0`, `μN {cᵢ = ±cⱼ} = 0`
(i ≠ j). Not proved here: the null walls, the energy (D0n) chamber identity, the identification
of the chamber integral with the record cell enclosures, family, WP coverage, radius or local
maximality. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768
set_option backward.isDefEq.respectTransparency false
namespace Bolza.NativeChamberMass
open Set Topology Filter Bundle MeasureTheory
open scoped Manifold ContDiff ENNReal InnerProductSpace
open GluedCurve

attribute [local instance] T3AxialBaseline.sourcePseudoMetric
  T3AxialBaseline.sourceCharts T3AxialBaseline.sourceManifold
local notation "P" => 𝓘(ℝ,ThinPartFermi.Plane)
local notation "crd" => SphereGeneratorAction.coordinates

/-- Wall-free lower bound: pairwise a.e.-disjoint measure-preserving images of `T` and a
nonnegative invariant integrable `f` give `card · ∫_T f ≤ ∫ f`. No covering premise. -/
theorem integral_chambers_le {X ι : Type*} [MeasurableSpace X] [Fintype ι]
    (μ : Measure X) (T : Set X) (F : ι → X ≃ᵐ X)
    (hm : ∀ i, MeasurePreserving (F i) μ μ) (hT : MeasurableSet T)
    (hd : Pairwise (fun i j => AEDisjoint μ (F i '' T) (F j '' T)))
    (f : X → ℝ) (hf0 : ∀ x, 0 ≤ f x) (hi : Integrable f μ)
    (hf : ∀ i, ∀ x ∈ T, f (F i x) = f x) :
    (Fintype.card ι : ℝ) * (∫ x in T, f x ∂μ) ≤ ∫ x, f x ∂μ := by
  classical
  have hsets (i : ι) : MeasurableSet (F i '' T) :=
    (F i).measurableEmbedding.measurableSet_image.mpr hT
  have he := integral_iUnion_ae (fun i => (hsets i).nullMeasurableSet) hd
    (hi.integrableOn : IntegrableOn f (⋃ i, F i '' T) μ)
  rw [tsum_fintype] at he
  have hpiece (i : ι) : (∫ x in F i '' T, f x ∂μ) = ∫ x in T, f x ∂μ := by
    rw [(hm i).setIntegral_image_emb (F i).measurableEmbedding]
    apply setIntegral_congr_fun hT
    exact hf i
  simp_rw [hpiece] at he
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at he
  rw [← he]
  exact setIntegral_le_integral hi (Filter.Eventually.of_forall hf0)

/-- Wall-free source form: `48 · ∫_{chamber} f ≤ ∫ f` from the 48 coordinate symmetries. -/
theorem source_integral_ge_48 {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (J : X → ThinPartCoordinateChambers.V) (hJ : Measurable J)
    (D : ThinPartCoordinateChambers.Label → X ≃ᵐ X)
    (hD : ∀ g x, J (D g x) = ThinPartCoordinateChambers.motion g (J x))
    (hm : ∀ g, MeasurePreserving (D g).symm μ μ)
    (f : X → ℝ) (hf0 : ∀ x, 0 ≤ f x) (hi : Integrable f μ)
    (hf : ∀ g, ∀ x ∈ ThinPartCoordinateChambers.sourceChamber J, f ((D g).symm x) = f x) :
    48 * (∫ x in ThinPartCoordinateChambers.sourceChamber J, f x ∂μ) ≤ ∫ x, f x ∂μ := by
  have ht := ThinPartCoordinateChambers.source_tiles J (fun g => (D g).toEquiv) hD
  have h := integral_chambers_le μ (ThinPartCoordinateChambers.sourceChamber J)
    (fun g => (D g).symm) hm (hJ ThinPartCoordinateChambers.chamber_open.measurableSet)
    (fun g k hne => (ht.1 hne).aedisjoint) f hf0 hi hf
  simpa only [ThinPartCoordinateChambers.label_card, Nat.cast_ofNat] using h

theorem component_continuous {J : Type*} (s : Finset J) (coef : J → ℝ) (a b : J → ℕ)
    (c d : J → Fin 2) (n : Fin 3) : Continuous (T3NativeTrialLaws.component s coef a b c d n) :=
  EquivariantTrial.continuous_trial s coef a b c d n

section Native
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
local notation "M0n" => LocalMaximalitySourceRayleigh.massForm G.group G.disjoint
  G.projection G.quotient G.projection_eq G.localDiffeo HG A

/-- Each squared trial component is νN-integrable (continuous on the compact curve). -/
theorem component_sq_integrable {J : Type*} (s : Finset J) (coef : J → ℝ) (a b : J → ℕ)
    (c d : J → Fin 2) (n : Fin 3) :
    Integrable (fun p => T3NativeTrialLaws.component s coef a b c d n p ^ 2) νN := by
  haveI := T3NativeWPMeasure.finite_native_volume G
  haveI : CompactSpace Space := CurveTopology.compact_space
  exact integrableOn_univ.mp
    (((component_continuous s coef a b c d n).pow 2).continuousOn.integrableOn_compact
      isCompact_univ)

/-- The actual summed trial mass is 48 times its chamber integral (null walls explicit). -/
theorem trial_mass_48 {J : Type*} (s : Finset J) (coef : J → ℝ) (a b : J → ℕ)
    (c d : J → Fin 2) :
    letI : RiemannianBundle (fun p : Space => TangentSpace P p) := gR
    letI : IsContMDiffRiemannianBundle P ω ThinPartFermi.Plane
        (fun p : Space => TangentSpace P p) :=
      ThinPartSourceMetricRegularity.source_analytic_bundle G.projection G.localDiffeo HG
        (LocalMaximalityCurveDensityTransport.sourceCover_surjective G.group G.projection
          G.quotient G.projection_eq)
    letI : IsContMDiffRiemannianBundle P 1 ThinPartFermi.Plane
        (fun p : Space => TangentSpace P p) :=
      IsContMDiffRiemannianBundle.of_le (n:=ω) (by simp)
    (∀ i : Fin 3, μN {p | crd p i = 0} = 0) →
    (∀ i j : Fin 3, i ≠ j → μN {p | crd p i = crd p j} = 0) →
    (∀ i j : Fin 3, i ≠ j → μN {p | crd p i = -crd p j} = 0) →
    ∀ T : Fin 3 → H0,
      (∀ n, ∀ᵐ p ∂μN, (sv (T n) : Space → ℝ) p = T3NativeTrialLaws.component s coef a b c d n p) →
      ∑ n : Fin 3, M0n (T n) (T n) =
        48 * ∫ p in ThinPartCoordinateChambers.sourceChamber crd,
          ∑ n : Fin 3, T3NativeTrialLaws.component s coef a b c d n p ^ 2 ∂νN := by
  letI : RiemannianBundle (fun p : Space => TangentSpace P p) := gR
  letI : IsContMDiffRiemannianBundle P ω ThinPartFermi.Plane
      (fun p : Space => TangentSpace P p) :=
    ThinPartSourceMetricRegularity.source_analytic_bundle G.projection G.localDiffeo HG
      (LocalMaximalityCurveDensityTransport.sourceCover_surjective G.group G.projection
        G.quotient G.projection_eq)
  letI : IsContMDiffRiemannianBundle P 1 ThinPartFermi.Plane
      (fun p : Space => TangentSpace P p) :=
    IsContMDiffRiemannianBundle.of_le (n:=ω) (by simp)
  intro h0 hp hn T hT
  have hv : νN = μN := T3NativeWPMeasure.native_volume G
  have hint := component_sq_integrable G s coef a b c d
  have hiν : Integrable
      (fun p => ∑ n : Fin 3, T3NativeTrialLaws.component s coef a b c d n p ^ 2) νN :=
    integrable_finsetSum _ (fun n _ => hint n)
  have hsum : ∫ p, ∑ n : Fin 3, T3NativeTrialLaws.component s coef a b c d n p ^ 2 ∂νN =
      ∑ n : Fin 3, ∫ p, T3NativeTrialLaws.component s coef a b c d n p ^ 2 ∂νN :=
    integral_finsetSum _ (fun n _ => hint n)
  have hM : ∀ n : Fin 3, M0n (T n) (T n) =
      ∫ p, T3NativeTrialLaws.component s coef a b c d n p ^ 2 ∂νN := fun n =>
    (T3NativeTrialFrame.trial_integrals G A s coef a b c d n (T n) (hT n)).2
  rw [Finset.sum_congr rfl (fun n _ => hM n), ← hsum]
  rw [hv] at hiν ⊢
  exact NativeChamberLabels.mass_48 G s coef a b c d h0 hp hn hiν

/-- Wall-free lower bound for the actual summed trial mass: no null-wall premise. -/
theorem trial_mass_ge_48 {J : Type*} (s : Finset J) (coef : J → ℝ) (a b : J → ℕ)
    (c d : J → Fin 2) :
    letI : RiemannianBundle (fun p : Space => TangentSpace P p) := gR
    letI : IsContMDiffRiemannianBundle P ω ThinPartFermi.Plane
        (fun p : Space => TangentSpace P p) :=
      ThinPartSourceMetricRegularity.source_analytic_bundle G.projection G.localDiffeo HG
        (LocalMaximalityCurveDensityTransport.sourceCover_surjective G.group G.projection
          G.quotient G.projection_eq)
    letI : IsContMDiffRiemannianBundle P 1 ThinPartFermi.Plane
        (fun p : Space => TangentSpace P p) :=
      IsContMDiffRiemannianBundle.of_le (n:=ω) (by simp)
    ∀ T : Fin 3 → H0,
      (∀ n, ∀ᵐ p ∂μN, (sv (T n) : Space → ℝ) p = T3NativeTrialLaws.component s coef a b c d n p) →
      48 * ∫ p in ThinPartCoordinateChambers.sourceChamber crd,
          ∑ n : Fin 3, T3NativeTrialLaws.component s coef a b c d n p ^ 2 ∂νN ≤
        ∑ n : Fin 3, M0n (T n) (T n) := by
  letI : RiemannianBundle (fun p : Space => TangentSpace P p) := gR
  letI : IsContMDiffRiemannianBundle P ω ThinPartFermi.Plane
      (fun p : Space => TangentSpace P p) :=
    ThinPartSourceMetricRegularity.source_analytic_bundle G.projection G.localDiffeo HG
      (LocalMaximalityCurveDensityTransport.sourceCover_surjective G.group G.projection
        G.quotient G.projection_eq)
  letI : IsContMDiffRiemannianBundle P 1 ThinPartFermi.Plane
      (fun p : Space => TangentSpace P p) :=
    IsContMDiffRiemannianBundle.of_le (n:=ω) (by simp)
  intro T hT
  have hv : νN = μN := T3NativeWPMeasure.native_volume G
  have hint := component_sq_integrable G s coef a b c d
  have hiν : Integrable
      (fun p => ∑ n : Fin 3, T3NativeTrialLaws.component s coef a b c d n p ^ 2) νN :=
    integrable_finsetSum _ (fun n _ => hint n)
  have hsum : ∫ p, ∑ n : Fin 3, T3NativeTrialLaws.component s coef a b c d n p ^ 2 ∂νN =
      ∑ n : Fin 3, ∫ p, T3NativeTrialLaws.component s coef a b c d n p ^ 2 ∂νN :=
    integral_finsetSum _ (fun n _ => hint n)
  have hM : ∀ n : Fin 3, M0n (T n) (T n) =
      ∫ p, T3NativeTrialLaws.component s coef a b c d n p ^ 2 ∂νN := fun n =>
    (T3NativeTrialFrame.trial_integrals G A s coef a b c d n (T n) (hT n)).2
  rw [Finset.sum_congr rfl (fun n _ => hM n), ← hsum]
  rw [hv] at hiν ⊢
  have hR : ∀ g : ThinPartCoordinateChambers.Label, ∃ D : Space ≃ₜ Space,
      (∀ p, crd (D p) = ThinPartCoordinateChambers.motion g (crd p)) ∧
      MeasurePreserving (D : Space → Space) μN μN := fun g => NativeChamberLabels.realized G g
  choose D hD hm using hR
  refine source_integral_ge_48 μN crd NativeChamberLabels.coordinates_measurable
    (fun g => (D g).toMeasurableEquiv) (fun g x => hD g x)
    (fun g => MeasurePreserving.symm (D g).toMeasurableEquiv (hm g)) _
    (fun p => Finset.sum_nonneg (fun n _ => sq_nonneg _)) hiν ?_
  intro g x _
  have hx : (D g) ((D g).toMeasurableEquiv.symm x) = x :=
    (D g).toMeasurableEquiv.apply_symm_apply x
  have hy := hD g ((D g).toMeasurableEquiv.symm x)
  rw [hx] at hy
  try dsimp only
  rw [← NativeChamberLabels.massDensity_coordinates, ← NativeChamberLabels.massDensity_coordinates,
    hy, NativeChamberLabels.massDensity_motion]

end Native

end Bolza.NativeChamberMass

run_cmd do
  for n in [
    ``Bolza.NativeChamberMass.component_sq_integrable,
    ``Bolza.NativeChamberMass.integral_chambers_le,
    ``Bolza.NativeChamberMass.source_integral_ge_48,
    ``Bolza.NativeChamberMass.trial_mass_48,
    ``Bolza.NativeChamberMass.trial_mass_ge_48] do
    let info ← Lean.getConstInfo n
    if info.type.hasSorry then Lean.throwError m!"{n}: recovery in TYPE"
    if let some value := info.value? then
      if value.hasSorry then Lean.throwError m!"{n}: recovery in VALUE"

#print axioms Bolza.NativeChamberMass.component_sq_integrable
#print axioms Bolza.NativeChamberMass.integral_chambers_le
#print axioms Bolza.NativeChamberMass.source_integral_ge_48
#print axioms Bolza.NativeChamberMass.trial_mass_48
#print axioms Bolza.NativeChamberMass.trial_mass_ge_48
