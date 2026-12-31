/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.NativeChamberMass
public import Bolza.LocalMaximalitySourceGradientLinearity

/-! The actual summed trial energy `∑ₙ D0n (T n) (T n)` is at most 48 times one CLOSED chamber
integral of the actual H1 gradient density. No null-wall premise.

On the SAME G, native volume `μN`, full actual H1 with value `sv` and selected gradient `sg`,
and the actual energy form D0n (`= ∫ ⟪sg u, sg u⟫ dμN`, `ThinPartSourceOperator.dirichlet`).

Label part (no premise):
* `closedChamber`: `{x | 0 ≤ x₂ ≤ x₁ ≤ x₀}`; `closed_cover`: every vector is moved into it by
  some signed permutation (sort the absolute values).
* `integral_le_closed_48`: for 48 measure-preserving maps `D g` with `J (D g x) = motion g (J x)`
  and a nonnegative integrable f with `f ∘ D g =ᵐ f` for EVERY label,
  `∫ f ≤ 48 · ∫_{J⁻¹ closedChamber} f`. Overlaps on walls only enlarge the right side.

Actual curve:
* `transport_of_iso`: a smooth, measure- and metric-preserving homeomorphism φ transports every
  H1 element u to an H1 element w with `sv w =ᵐ sv u ∘ φ` and pointwise a.e.
  `⟪sg w, sg w⟫ = ⟪sg u, sg u⟫ ∘ φ` (`LocalMaximalitySourceIsometryH1.action_gradient`).
* `realized_transport`: for EVERY label g a homeomorphism D with the coordinate law, `μN`
  preservation and this H1 transport property (generated from the actual reciprocal, negation,
  cycle, reflection and quarter turn; the property is closed under composition).
* `component_motion`: `componentₙ (D p) = sign(εₙ) · component_{σ n} p`.
* `energy_density_invariant`: for EVERY H1 triple T with `sv (T n) =ᵐ componentₙ` and EVERY
  label, the summed density `∑ₙ ⟪sg (T n), sg (T n)⟫` is a.e. invariant under the label map.
* `trial_energy_le_48` (no wall premise):
  `∑ₙ D0n (T n) (T n) ≤ 48 · ∫_{crd⁻¹ closedChamber} ∑ₙ ⟪sg (T n), sg (T n)⟫ dμN`.

Not proved here: the pointwise identification of `⟪sg (T n), sg (T n)⟫` with the coefficient
density `4‖coefficientₙ‖²` on the chamber, the null walls, the identification of the chamber
integrals with the record cell enclosures, family, WP coverage, radius or local maximality. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768
set_option backward.isDefEq.respectTransparency false
namespace Bolza.NativeChamberEnergy
open Set Topology Filter Bundle MeasureTheory
open scoped Manifold ContDiff ENNReal InnerProductSpace
open GluedCurve GeneratorTransport
open ThinPartCoordinateChambers (Label V motion motion_apply)

attribute [local instance] T3AxialBaseline.sourcePseudoMetric
  T3AxialBaseline.sourceCharts T3AxialBaseline.sourceManifold
local notation "P" => 𝓘(ℝ,ThinPartFermi.Plane)
local notation "crd" => SphereGeneratorAction.coordinates
local notation "sgn" => ThinPartCoordinateChambers.sign

section Labels

/-- The closed chamber `{x | 0 ≤ x₂ ≤ x₁ ≤ x₀}`. -/
def closedChamber : Set V := {x | 0 ≤ x 2 ∧ x 2 ≤ x 1 ∧ x 1 ≤ x 0}

theorem closedChamber_measurable : MeasurableSet closedChamber := by
  have h1 : MeasurableSet {x : V | 0 ≤ x 2} :=
    measurableSet_le measurable_const (measurable_pi_apply 2)
  have h2 : MeasurableSet {x : V | x 2 ≤ x 1} :=
    measurableSet_le (measurable_pi_apply 2) (measurable_pi_apply 1)
  have h3 : MeasurableSet {x : V | x 1 ≤ x 0} :=
    measurableSet_le (measurable_pi_apply 1) (measurable_pi_apply 0)
  exact h1.inter (h2.inter h3)

theorem sign_abs_mul (r : ℝ) : sgn (decide (r < 0)) * r = |r| := by
  by_cases hr : r < 0
  · simp [ThinPartCoordinateChambers.sign, hr, abs_of_neg hr]
  · simp [ThinPartCoordinateChambers.sign, hr, abs_of_nonneg (not_lt.mp hr)]

/-- Every vector is moved into the closed chamber by some signed permutation. -/
theorem closed_cover (x : V) : ∃ g : Label, motion g x ∈ closedChamber := by
  obtain ⟨p, hp⟩ := ThinPartCoordinateChambers.sort_abs x
  refine ⟨(p, fun i => decide (x (p i) < 0)), ?_⟩
  have hm : ∀ i, motion (p, fun i => decide (x (p i) < 0)) x i = |x (p i)| := by
    intro i
    rw [motion_apply]
    exact sign_abs_mul (x (p i))
  simp only [closedChamber, Set.mem_setOf_eq]
  refine ⟨?_, ?_, ?_⟩
  · rw [hm]
    exact abs_nonneg _
  · rw [hm, hm]
    exact hp (show (1 : Fin 3) ≤ 2 by decide)
  · rw [hm, hm]
    exact hp (show (0 : Fin 3) ≤ 1 by decide)

/-- Wall-free closed-chamber upper bound: `∫ f ≤ 48 · ∫_{J⁻¹ closedChamber} f` for a
nonnegative integrable f that is a.e. invariant under 48 measure-preserving label maps. -/
theorem integral_le_closed_48 {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (J : X → V) (hJ : Measurable J) (D : Label → X ≃ᵐ X)
    (hD : ∀ g x, J (D g x) = motion g (J x))
    (hm : ∀ g, MeasurePreserving (D g) μ μ)
    (f : X → ℝ) (hf0 : ∀ x, 0 ≤ f x) (hi : Integrable f μ)
    (hf : ∀ g, (fun x => f (D g x)) =ᵐ[μ] f) :
    ∫ x, f x ∂μ ≤ 48 * ∫ x in J ⁻¹' closedChamber, f x ∂μ := by
  classical
  have hK : MeasurableSet (J ⁻¹' closedChamber) := hJ closedChamber_measurable
  have hS : ∀ g, MeasurableSet ((D g) ⁻¹' (J ⁻¹' closedChamber)) :=
    fun g => (D g).measurable hK
  have hpt : ∀ x, f x ≤ ∑ g : Label, ((D g) ⁻¹' (J ⁻¹' closedChamber)).indicator f x := by
    intro x
    obtain ⟨g, hg⟩ := closed_cover (J x)
    have hx : x ∈ (D g) ⁻¹' (J ⁻¹' closedChamber) := by
      show J (D g x) ∈ closedChamber
      rw [hD]
      exact hg
    calc f x = ((D g) ⁻¹' (J ⁻¹' closedChamber)).indicator f x :=
          (Set.indicator_of_mem hx f).symm
      _ ≤ ∑ k : Label, ((D k) ⁻¹' (J ⁻¹' closedChamber)).indicator f x :=
          Finset.single_le_sum
            (f := fun k => ((D k) ⁻¹' (J ⁻¹' closedChamber)).indicator f x)
            (fun k _ => Set.indicator_nonneg (fun y _ => hf0 y) x) (Finset.mem_univ g)
  have hint : ∀ g, Integrable (((D g) ⁻¹' (J ⁻¹' closedChamber)).indicator f) μ :=
    fun g => hi.indicator (hS g)
  have hpiece : ∀ g, ∫ x, ((D g) ⁻¹' (J ⁻¹' closedChamber)).indicator f x ∂μ =
      ∫ x in J ⁻¹' closedChamber, f x ∂μ := by
    intro g
    rw [integral_indicator (hS g)]
    have h1 : ∫ x in (D g) ⁻¹' (J ⁻¹' closedChamber), f x ∂μ =
        ∫ x in (D g) ⁻¹' (J ⁻¹' closedChamber), f (D g x) ∂μ :=
      integral_congr_ae (ae_restrict_of_ae (hf g).symm)
    rw [h1]
    exact (hm g).setIntegral_preimage_emb (D g).measurableEmbedding f _
  calc ∫ x, f x ∂μ
      ≤ ∫ x, ∑ g : Label, ((D g) ⁻¹' (J ⁻¹' closedChamber)).indicator f x ∂μ :=
        integral_mono hi (integrable_finsetSum _ (fun g _ => hint g)) hpt
    _ = ∑ g : Label, ∫ x, ((D g) ⁻¹' (J ⁻¹' closedChamber)).indicator f x ∂μ :=
        integral_finsetSum _ (fun g _ => hint g)
    _ = ∑ _g : Label, ∫ x in J ⁻¹' closedChamber, f x ∂μ :=
        Finset.sum_congr rfl (fun g _ => hpiece g)
    _ = 48 * ∫ x in J ⁻¹' closedChamber, f x ∂μ := by
        rw [Finset.sum_const, Finset.card_univ, ThinPartCoordinateChambers.label_card,
          nsmul_eq_mul]
        norm_num

end Labels

section Trial
variable {ι : Type*} (s : Finset ι) (coef : ι → ℝ) (a b : ι → ℕ) (c d : ι → Fin 2)

/-- A coordinate label law moves the literal trial components by the same signed permutation. -/
theorem component_motion (g : Label) (D : Space → Space)
    (hD : ∀ p, crd (D p) = motion g (crd p)) (n : Fin 3) (p : Space) :
    T3NativeTrialLaws.component s coef a b c d n (D p) =
      sgn (g.2 n) * T3NativeTrialLaws.component s coef a b c d (g.1 n) p := by
  unfold T3NativeTrialLaws.component EquivariantTrial.trial
  rw [hD, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [NativeChamberLabels.basis_motion, motion_apply]
  ring

end Trial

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
local notation "sg" => ThinPartSourceH1.gradient G.group G.disjoint G.projection G.quotient
  G.projection_eq G.localDiffeo HG A
local notation "D0n" => LocalMaximalitySourceRayleigh.energyForm G.group G.disjoint
  G.projection G.quotient G.projection_eq G.localDiffeo HG A

/-- A smooth measure- and metric-preserving homeomorphism transports every actual H1 element
together with its pointwise gradient density. -/
theorem transport_of_iso (φ : Space ≃ₜ Space) :
    letI : RiemannianBundle (fun p : Space => TangentSpace P p) := gR
    letI : IsContMDiffRiemannianBundle P ω ThinPartFermi.Plane
        (fun p : Space => TangentSpace P p) :=
      ThinPartSourceMetricRegularity.source_analytic_bundle G.projection G.localDiffeo HG
        (LocalMaximalityCurveDensityTransport.sourceCover_surjective G.group G.projection
          G.quotient G.projection_eq)
    letI : IsContMDiffRiemannianBundle P 1 ThinPartFermi.Plane
        (fun p : Space => TangentSpace P p) :=
      IsContMDiffRiemannianBundle.of_le (n:=ω) (by simp)
    ∀ (hφ : ContMDiff P P ∞ (φ : Space → Space))
      (hφs : ContMDiff P P ∞ (φ.symm : Space → Space))
      (hmp : MeasurePreserving (φ : Space → Space) μN μN)
      (_hiso : ∀ p (v w : TangentSpace P p),
        @inner ℝ (TangentSpace P (φ p)) _ (mfderiv P P φ p v) (mfderiv P P φ p w) =
          @inner ℝ (TangentSpace P p) _ v w),
    ∀ u : H0, ∃ w : H0,
      ((sv w : Lp ℝ 2 μN) : Space → ℝ) =ᵐ[μN] (fun p => (sv u : Space → ℝ) (φ p)) ∧
      (fun p => @inner ℝ (TangentSpace P p) _ (sg w p) (sg w p)) =ᵐ[μN]
        (fun p => @inner ℝ (TangentSpace P (φ p)) _ (sg u (φ p)) (sg u (φ p))) := by
  letI : RiemannianBundle (fun p : Space => TangentSpace P p) := gR
  letI : IsContMDiffRiemannianBundle P ω ThinPartFermi.Plane
      (fun p : Space => TangentSpace P p) :=
    ThinPartSourceMetricRegularity.source_analytic_bundle G.projection G.localDiffeo HG
      (LocalMaximalityCurveDensityTransport.sourceCover_surjective G.group G.projection
        G.quotient G.projection_eq)
  letI : IsContMDiffRiemannianBundle P 1 ThinPartFermi.Plane
      (fun p : Space => TangentSpace P p) :=
    IsContMDiffRiemannianBundle.of_le (n:=ω) (by simp)
  intro hφ hφs hmp hiso u
  refine ⟨LocalMaximalitySourceIsometryH1.action G.group G.disjoint G.projection G.quotient
      G.projection_eq G.localDiffeo HG A φ hφ hφs hmp hiso u, ?_, ?_⟩
  · rw [LocalMaximalitySourceIsometryH1.action_value G.group G.disjoint G.projection
      G.quotient G.projection_eq G.localDiffeo HG A φ hφ hφs hmp hiso u]
    exact Lp.coeFn_compMeasurePreserving (sv u) hmp
  · filter_upwards [LocalMaximalitySourceIsometryH1.action_gradient G.group G.disjoint
      G.projection G.quotient G.projection_eq G.localDiffeo HG A φ hφ hφs hmp hiso u]
      with p hp
    rw [hp]
    exact LocalMaximalitySourceIsometryH1.tfield_inner φ hφ hφs hiso (sg u) (sg u) p

/-- EVERY label is realized by an actual homeomorphism with the coordinate law, preservation of
`μN`, and the H1 transport property with gradient densities. -/
theorem realized_transport (g : Label) :
    letI : RiemannianBundle (fun p : Space => TangentSpace P p) := gR
    letI : IsContMDiffRiemannianBundle P ω ThinPartFermi.Plane
        (fun p : Space => TangentSpace P p) :=
      ThinPartSourceMetricRegularity.source_analytic_bundle G.projection G.localDiffeo HG
        (LocalMaximalityCurveDensityTransport.sourceCover_surjective G.group G.projection
          G.quotient G.projection_eq)
    letI : IsContMDiffRiemannianBundle P 1 ThinPartFermi.Plane
        (fun p : Space => TangentSpace P p) :=
      IsContMDiffRiemannianBundle.of_le (n:=ω) (by simp)
    ∃ D : Space ≃ₜ Space, (∀ p, crd (D p) = motion g (crd p)) ∧
      MeasurePreserving (D : Space → Space) μN μN ∧
      ∀ u : H0, ∃ w : H0,
        ((sv w : Lp ℝ 2 μN) : Space → ℝ) =ᵐ[μN] (fun p => (sv u : Space → ℝ) (D p)) ∧
        (fun p => @inner ℝ (TangentSpace P p) _ (sg w p) (sg w p)) =ᵐ[μN]
          (fun p => @inner ℝ (TangentSpace P (D p)) _ (sg u (D p)) (sg u (D p))) := by
  letI : RiemannianBundle (fun p : Space => TangentSpace P p) := gR
  letI : IsContMDiffRiemannianBundle P ω ThinPartFermi.Plane
      (fun p : Space => TangentSpace P p) :=
    ThinPartSourceMetricRegularity.source_analytic_bundle G.projection G.localDiffeo HG
      (LocalMaximalityCurveDensityTransport.sourceCover_surjective G.group G.projection
        G.quotient G.projection_eq)
  letI : IsContMDiffRiemannianBundle P 1 ThinPartFermi.Plane
      (fun p : Space => TangentSpace P p) :=
    IsContMDiffRiemannianBundle.of_le (n:=ω) (by simp)
  refine NativeChamberLabels.generate {g | ∃ D : Space ≃ₜ Space,
      (∀ p, crd (D p) = motion g (crd p)) ∧ MeasurePreserving (D : Space → Space) μN μN ∧
      ∀ u : H0, ∃ w : H0,
        ((sv w : Lp ℝ 2 μN) : Space → ℝ) =ᵐ[μN] (fun p => (sv u : Space → ℝ) (D p)) ∧
        (fun p => @inner ℝ (TangentSpace P p) _ (sg w p) (sg w p)) =ᵐ[μN]
          (fun p => @inner ℝ (TangentSpace P (D p)) _ (sg u (D p)) (sg u (D p)))}
    ?_ ?_ ?_ ?_ ?_ ?_ g
  · rintro g ⟨D, hD, hmD, htD⟩ k ⟨E, hE, hmE, htE⟩
    refine ⟨E.trans D, fun p => ?_, hmD.comp hmE, ?_⟩
    · rw [NativeChamberLabels.motion_mul, Homeomorph.trans_apply, hD, hE]
    · intro u
      obtain ⟨w1, hv1, hd1⟩ := htD u
      obtain ⟨w2, hv2, hd2⟩ := htE w1
      refine ⟨w2, ?_, ?_⟩
      · exact hv2.trans (hmE.quasiMeasurePreserving.ae_eq_comp hv1)
      · exact hd2.trans (hmE.quasiMeasurePreserving.ae_eq_comp hd1)
  · have hφ : ContMDiff P P ∞ (Generator.reciprocal.homeomorph : Space → Space) :=
      (T3NativeGeneratorAction.realGenerator G .reciprocal).contMDiff.of_le le_top
    have hφs : ContMDiff P P ∞ (Generator.reciprocal.homeomorph.symm : Space → Space) :=
      (T3NativeGeneratorAction.realGenerator G .reciprocal).symm.contMDiff.of_le le_top
    have hmp := T3NativeTrialLaws.generator_measurePreserving G .reciprocal
    exact ⟨Generator.reciprocal.homeomorph,
      fun p => (SphereGeneratorAction.coordinate_matrix .reciprocal p).trans
        (NativeChamberLabels.motion_LX _).symm, hmp,
      transport_of_iso G A Generator.reciprocal.homeomorph hφ hφs hmp
        (fun p v w => T3NativeWPGenerators.metric G .reciprocal p v w)⟩
  · have hφ : ContMDiff P P ∞ (Generator.negation.homeomorph : Space → Space) :=
      (T3NativeGeneratorAction.realGenerator G .negation).contMDiff.of_le le_top
    have hφs : ContMDiff P P ∞ (Generator.negation.homeomorph.symm : Space → Space) :=
      (T3NativeGeneratorAction.realGenerator G .negation).symm.contMDiff.of_le le_top
    have hmp := T3NativeTrialLaws.generator_measurePreserving G .negation
    exact ⟨Generator.negation.homeomorph,
      fun p => (SphereGeneratorAction.coordinate_matrix .negation p).trans
        (NativeChamberLabels.motion_LZ _).symm, hmp,
      transport_of_iso G A Generator.negation.homeomorph hφ hφs hmp
        (fun p v w => T3NativeWPGenerators.metric G .negation p v w)⟩
  · have hφ : ContMDiff P P ∞ (GlobalReflection.homeomorph : Space → Space) :=
      (T3NativeWPReflection.realDiffeomorph G).contMDiff.of_le le_top
    have hφs : ContMDiff P P ∞ (GlobalReflection.homeomorph.symm : Space → Space) :=
      (T3NativeWPReflection.realDiffeomorph G).symm.contMDiff.of_le le_top
    have hmp := T3NativeReflectionAction.reflection_measurePreserving G
    exact ⟨GlobalReflection.homeomorph, NativeChamberLabels.reflection_coordinates, hmp,
      transport_of_iso G A GlobalReflection.homeomorph hφ hφs hmp
        (fun p v w => T3NativeWPReflection.metric G p v w)⟩
  · have hφ : ContMDiff P P ∞ (Generator.cycle.homeomorph : Space → Space) :=
      (T3NativeGeneratorAction.realGenerator G .cycle).contMDiff.of_le le_top
    have hφs : ContMDiff P P ∞ (Generator.cycle.homeomorph.symm : Space → Space) :=
      (T3NativeGeneratorAction.realGenerator G .cycle).symm.contMDiff.of_le le_top
    have hmp := T3NativeTrialLaws.generator_measurePreserving G .cycle
    exact ⟨Generator.cycle.homeomorph,
      fun p => (SphereGeneratorAction.coordinate_matrix .cycle p).trans
        (NativeChamberLabels.motion_LC _).symm, hmp,
      transport_of_iso G A Generator.cycle.homeomorph hφ hφs hmp
        (fun p v w => T3NativeWPGenerators.metric G .cycle p v w)⟩
  · have hφ : ContMDiff P P ∞ (GlobalQuarter.homeomorph : Space → Space) :=
      (T3NativeQuarter.realQuarter G).contMDiff.of_le le_top
    have hφs : ContMDiff P P ∞ (GlobalQuarter.homeomorph.symm : Space → Space) :=
      (T3NativeQuarter.realQuarter G).symm.contMDiff.of_le le_top
    have hmp := T3NativeQuarter.quarter_measurePreserving G
    exact ⟨GlobalQuarter.homeomorph,
      fun p => (GlobalQuarter.coordinate_law p).trans (NativeChamberLabels.motion_LQ _).symm,
      hmp, transport_of_iso G A GlobalQuarter.homeomorph hφ hφs hmp
        (fun p v w => T3NativeQuarter.metric G p v w)⟩

/-- The summed actual H1 gradient density of an admitted trial triple is a.e. invariant under
EVERY one of the 48 label maps. -/
theorem energy_density_invariant {ι : Type*} (s : Finset ι) (coef : ι → ℝ) (a b : ι → ℕ)
    (c d : ι → Fin 2) :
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
      ∀ g : Label, ∃ D : Space ≃ₜ Space, (∀ p, crd (D p) = motion g (crd p)) ∧
        MeasurePreserving (D : Space → Space) μN μN ∧
        (fun p => ∑ n : Fin 3,
            @inner ℝ (TangentSpace P (D p)) _ (sg (T n) (D p)) (sg (T n) (D p))) =ᵐ[μN]
          (fun p => ∑ n : Fin 3, @inner ℝ (TangentSpace P p) _ (sg (T n) p) (sg (T n) p)) := by
  letI : RiemannianBundle (fun p : Space => TangentSpace P p) := gR
  letI : IsContMDiffRiemannianBundle P ω ThinPartFermi.Plane
      (fun p : Space => TangentSpace P p) :=
    ThinPartSourceMetricRegularity.source_analytic_bundle G.projection G.localDiffeo HG
      (LocalMaximalityCurveDensityTransport.sourceCover_surjective G.group G.projection
        G.quotient G.projection_eq)
  letI : IsContMDiffRiemannianBundle P 1 ThinPartFermi.Plane
      (fun p : Space => TangentSpace P p) :=
    IsContMDiffRiemannianBundle.of_le (n:=ω) (by simp)
  haveI : CompactSpace Space := CurveTopology.compact_space
  intro T hT g
  obtain ⟨D, hD, hm, htr⟩ := realized_transport G A g
  refine ⟨D, hD, hm, ?_⟩
  choose w hv hd using fun n => htr (T n)
  -- each transported element is the signed permuted trial element
  have hw : ∀ n, w n = sgn (g.2 n) • T (g.1 n) := by
    intro n
    apply T3NativeGeneratorAction.eq_smul_of_ae G.group G.disjoint G.projection G.quotient
      G.projection_eq G.localDiffeo HG A
    have hTn : (sv (T n) : Space → ℝ) =ᵐ[μN] T3NativeTrialLaws.component s coef a b c d n :=
      hT n
    have hc := hm.quasiMeasurePreserving.ae_eq_comp hTn
    filter_upwards [hv n, hc, hT (g.1 n)] with p h1 h2 h3
    rw [h1]
    change (sv (T n) : Space → ℝ) (D p) = _
    have h2' : (sv (T n) : Space → ℝ) (D p) =
        T3NativeTrialLaws.component s coef a b c d n (D p) := h2
    rw [h2', component_motion s coef a b c d g D hD n p, h3]
  have hsq : ∀ n, (fun p => @inner ℝ (TangentSpace P p) _ (sg (w n) p) (sg (w n) p)) =ᵐ[μN]
      (fun p => @inner ℝ (TangentSpace P p) _ (sg (T (g.1 n)) p) (sg (T (g.1 n)) p)) := by
    intro n
    rw [hw n]
    filter_upwards [LocalMaximalitySourceGradientLinearity.gradient_smul G.group G.disjoint
      G.projection G.quotient G.projection_eq G.localDiffeo HG A (sgn (g.2 n)) (T (g.1 n))]
      with p hp
    rw [hp]
    have key : ∀ x : TangentSpace P p,
        @inner ℝ (TangentSpace P p) _ (sgn (g.2 n) • x) (sgn (g.2 n) • x) =
          @inner ℝ (TangentSpace P p) _ x x := by
      intro x
      rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc, ← sq,
        ThinPartCoordinateChambers.sign_sq, one_mul]
    exact key _
  have hall : ∀ᵐ p ∂μN, ∀ n : Fin 3,
      @inner ℝ (TangentSpace P (D p)) _ (sg (T n) (D p)) (sg (T n) (D p)) =
        @inner ℝ (TangentSpace P p) _ (sg (T (g.1 n)) p) (sg (T (g.1 n)) p) := by
    rw [ae_all_iff]
    intro n
    filter_upwards [hd n, hsq n] with p h1 h2
    exact h1.symm.trans h2
  filter_upwards [hall] with p hp
  exact (Finset.sum_congr rfl (fun n _ => hp n)).trans (Equiv.sum_comp g.1
    (fun m => @inner ℝ (TangentSpace P p) _ (sg (T m) p) (sg (T m) p)))

/-- Wall-free closed-chamber upper bound for the actual summed trial energy. -/
theorem trial_energy_le_48 {ι : Type*} (s : Finset ι) (coef : ι → ℝ) (a b : ι → ℕ)
    (c d : ι → Fin 2) :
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
      ∑ n : Fin 3, D0n (T n) (T n) ≤
        48 * ∫ p in crd ⁻¹' closedChamber,
          ∑ n : Fin 3, @inner ℝ (TangentSpace P p) _ (sg (T n) p) (sg (T n) p) ∂μN := by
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
  have hint : ∀ n : Fin 3,
      Integrable (fun p => @inner ℝ (TangentSpace P p) _ (sg (T n) p) (sg (T n) p)) μN :=
    fun n => ThinPartSourceOperator.pairing_integrable G.group G.disjoint G.projection
      G.quotient G.projection_eq G.localDiffeo HG A (T n) (T n)
  have hE : ∀ n : Fin 3, D0n (T n) (T n) =
      ∫ p, @inner ℝ (TangentSpace P p) _ (sg (T n) p) (sg (T n) p) ∂μN := by
    intro n
    rw [LocalMaximalitySourceRayleigh.energy_apply]
    rfl
  have hsum : ∑ n : Fin 3, D0n (T n) (T n) =
      ∫ p, ∑ n : Fin 3, @inner ℝ (TangentSpace P p) _ (sg (T n) p) (sg (T n) p) ∂μN := by
    rw [Finset.sum_congr rfl (fun n _ => hE n)]
    exact (integral_finsetSum _ (fun n _ => hint n)).symm
  rw [hsum]
  have hR := fun g : Label => energy_density_invariant G A s coef a b c d T hT g
  choose D hD hm hf using hR
  exact integral_le_closed_48 μN crd NativeChamberLabels.coordinates_measurable
    (fun g => (D g).toMeasurableEquiv) (fun g x => hD g x) (fun g => hm g)
    (fun p => ∑ n : Fin 3, @inner ℝ (TangentSpace P p) _ (sg (T n) p) (sg (T n) p))
    (fun p => Finset.sum_nonneg (fun n _ => real_inner_self_nonneg))
    (integrable_finsetSum _ (fun n _ => hint n)) (fun g => hf g)

end Native

end Bolza.NativeChamberEnergy

run_cmd do
  for n in [
    ``Bolza.NativeChamberEnergy.closedChamber_measurable,
    ``Bolza.NativeChamberEnergy.closed_cover,
    ``Bolza.NativeChamberEnergy.integral_le_closed_48,
    ``Bolza.NativeChamberEnergy.component_motion,
    ``Bolza.NativeChamberEnergy.transport_of_iso,
    ``Bolza.NativeChamberEnergy.realized_transport,
    ``Bolza.NativeChamberEnergy.energy_density_invariant,
    ``Bolza.NativeChamberEnergy.trial_energy_le_48] do
    let info ← Lean.getConstInfo n
    if info.type.hasSorry then Lean.throwError m!"{n}: recovery in TYPE"
    if let some value := info.value? then
      if value.hasSorry then Lean.throwError m!"{n}: recovery in VALUE"

#print axioms Bolza.NativeChamberEnergy.closedChamber_measurable
#print axioms Bolza.NativeChamberEnergy.closed_cover
#print axioms Bolza.NativeChamberEnergy.integral_le_closed_48
#print axioms Bolza.NativeChamberEnergy.component_motion
#print axioms Bolza.NativeChamberEnergy.transport_of_iso
#print axioms Bolza.NativeChamberEnergy.realized_transport
#print axioms Bolza.NativeChamberEnergy.energy_density_invariant
#print axioms Bolza.NativeChamberEnergy.trial_energy_le_48
