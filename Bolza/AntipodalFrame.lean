/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.AntipodalChange
public import Bolza.T3NativeTrialLaws

/-! The antipodal frame law.

The map of the composite antipodal change is `Antipodal.antipodal`
(`= negation ∘ reciprocal ∘ reflection`, by definition). It is NOT an involution:
`antipodal ∘ antipodal = hyperelliptic` (`Antipodal.square`), but its fourth power is the
identity (`Antipodal.fourth`). For the composite H1 action `R` of `antipodal_change`:

* `antipodal_frame`: everything of `antipodal_change`, plus `R⁴ = id` and surjectivity
  (from the value law, measure preservation and `Antipodal.fourth`), plus
  - the odd law: `sv u ∘ antipodal = -sv u` a.e. implies `R u = -u`;
  - the trial law: every full-H1 `u` with `sv u = κ · component n` a.e. (ANY trial
    coefficients, `T3NativeTrialLaws.component`) has `R u = -u`
    (`EquivariantTrial.antipodal_action`);
  - the frame law: for trials with `R (trial i) = -trial i` and a frame F that inherits
    every scalar trial law of every D0n/M0n-preserving surjective map (the exact clause of
    `T3NativeCharacterFrame.native_character_frame`), `R (F i) = -F i` and
    `ch.covector (D (F i)) = -D (F i)` a.e. for every coefficient map `D` with
    `D u =ᵐ raw (grad u)`.

So the antipodal hypotheses of `character_identity` hold on the native frame a.e.:
`gA.beltrami (ν n) = -ν n` (`AntipodalChange`) and `gA.covector (D (F i)) =ᵐ -D (F i)`.
Not proved here: the passage from these a.e. laws to the exact-equality hypotheses of
`character_identity` (or an a.e. variant of it), β ≠ 0, the trial energy bound, family,
WP coverage or any radius. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace Bolza.AntipodalFrame
open Complex Topology Filter Bundle MeasureTheory
open scoped Manifold ContDiff ComplexConjugate ENNReal
open GluedCurve CurveAtlas GeneratorTransport

local notation "P" => 𝓘(ℝ,ThinPartFermi.Plane)

/-- The composite map is `Antipodal.antipodal` by definition. -/
theorem map_antipodal (p : Space) :
    Generator.negation.homeomorph (Generator.reciprocal.homeomorph
      (GlobalReflection.homeomorph p)) = Antipodal.antipodal p := rfl

/-- Every actual trial component is odd under the antipodal map. -/
theorem component_antipodal {J : Type*} (s : Finset J) (coef : J → ℝ) (a b : J → ℕ)
    (c d : J → Fin 2) (n : Fin 3) (p : Space) :
    T3NativeTrialLaws.component s coef a b c d n (Antipodal.antipodal p) =
      -T3NativeTrialLaws.component s coef a b c d n p := by
  unfold T3NativeTrialLaws.component
  rw [EquivariantTrial.antipodal_action]
  rfl

attribute [local instance] T3AxialBaseline.sourcePseudoMetric
  T3AxialBaseline.sourceCharts T3AxialBaseline.sourceManifold

variable (G : WPNativeBolzaEvaluation.Geometry)
variable (A : ThinPartAmbientL2.Cover G.group G.disjoint)
local notation "gR" => LocalMaximalityModelMetric.bundle (gC:=G.metric)
local notation "HG" => LocalMaximalityCurveDensityRegularity.cover_isometry
  G.metric G.projection G.localDiffeo G.pullback
local notation "mu0" => ThinPartSourceVolume.metricVolume G.group G.disjoint G.quotient
local notation "H0" => ThinPartSourceH1.ScalarH1 G.group G.disjoint G.projection G.quotient
  G.projection_eq G.localDiffeo HG A
local notation "sv" => ThinPartSourceH1.value G.group G.disjoint G.projection G.quotient
  G.projection_eq G.localDiffeo HG A
local notation "GRAD" => ThinPartSourceH1.gradient G.group G.disjoint G.projection G.quotient
  G.projection_eq G.localDiffeo HG A
local notation "D0n" => LocalMaximalitySourceRayleigh.energyForm G.group G.disjoint
  G.projection G.quotient G.projection_eq G.localDiffeo HG A
local notation "M0n" => LocalMaximalitySourceRayleigh.massForm G.group G.disjoint
  G.projection G.quotient G.projection_eq G.localDiffeo HG A
local notation "RAW" => LocalMaximalityCurveH1Coefficient.raw MeasurableFrame.canonicalCover G.rho
local notation "NU" => GeneratorTransport.sourceSelected MeasurableFrame.canonicalCover G.rho

/-- The composite antipodal action: fourth power, surjectivity, odd, trial and frame laws. -/
theorem antipodal_frame :
    letI : RiemannianBundle (fun p : Space => TangentSpace P p) := gR
    letI : IsContMDiffRiemannianBundle P ω ThinPartFermi.Plane
        (fun p : Space => TangentSpace P p) :=
      ThinPartSourceMetricRegularity.source_analytic_bundle G.projection G.localDiffeo HG
        (LocalMaximalityCurveDensityTransport.sourceCover_surjective G.group G.projection
          G.quotient G.projection_eq)
    letI : IsContMDiffRiemannianBundle P 1 ThinPartFermi.Plane
        (fun p : Space => TangentSpace P p) :=
      IsContMDiffRiemannianBundle.of_le (n:=ω) (by simp)
    ∃ (R : H0 →ₗ[ℝ] H0) (ch : FormPullback.Change mu0),
      (∀ u, ((sv (R u) : Lp ℝ 2 mu0) : Space → ℝ) =ᵐ[mu0]
        fun p => (sv u : Space → ℝ) (Antipodal.antipodal p)) ∧
      (∀ u v, D0n (R u) (R v) = D0n u v) ∧ (∀ u v, M0n (R u) (R v) = M0n u v) ∧
      (∀ x, ch.map x = Antipodal.antipodal x) ∧ ch.anti = true ∧
      (∀ D : H0 →ₗ[ℝ] (Space → ℂ), (∀ u, D u =ᵐ[mu0] RAW (GRAD u)) →
        ∀ u, D (R u) =ᵐ[mu0] ch.covector (D u)) ∧
      (∀ n : Fin 3, ch.beltrami (NU n) = -NU n) ∧
      (∀ n : Fin 3, ch.beltrami (I • NU n) = I • NU n) ∧
      (∀ u, R (R (R (R u))) = u) ∧ Function.Surjective R ∧
      (∀ u, ((fun p => (sv u : Space → ℝ) (Antipodal.antipodal p)) =ᵐ[mu0]
        fun p => -(sv u : Space → ℝ) p) → R u = -u) ∧
      (∀ {J : Type} (s : Finset J) (coef : J → ℝ) (a b : J → ℕ) (c d : J → Fin 2)
        (n : Fin 3) (κ : ℝ) (u : H0),
        ((sv u : Lp ℝ 2 mu0) : Space → ℝ) =ᵐ[mu0]
          (fun p => κ * T3NativeTrialLaws.component s coef a b c d n p) → R u = -u) ∧
      ∀ (trial F : Fin 3 → H0), (∀ i, R (trial i) = -trial i) →
        (∀ R' : H0 →ₗ[ℝ] H0, (∀ u v, D0n (R' u) (R' v) = D0n u v) →
          (∀ u v, M0n (R' u) (R' v) = M0n u v) → Function.Surjective R' →
          ∀ (c : Fin 3 → ℝ) (σ : Fin 3 → Fin 3), (∀ i, R' (trial i) = c i • trial (σ i)) →
          ∀ i, R' (F i) = c i • F (σ i)) →
        (∀ i, R (F i) = -F i) ∧
        ∀ D : H0 →ₗ[ℝ] (Space → ℂ), (∀ u, D u =ᵐ[mu0] RAW (GRAD u)) →
          ∀ i, ch.covector (D (F i)) =ᵐ[mu0] -D (F i) := by
  letI : RiemannianBundle (fun p : Space => TangentSpace P p) := gR
  letI : IsContMDiffRiemannianBundle P ω ThinPartFermi.Plane
      (fun p : Space => TangentSpace P p) :=
    ThinPartSourceMetricRegularity.source_analytic_bundle G.projection G.localDiffeo HG
      (LocalMaximalityCurveDensityTransport.sourceCover_surjective G.group G.projection
        G.quotient G.projection_eq)
  letI : IsContMDiffRiemannianBundle P 1 ThinPartFermi.Plane
      (fun p : Space => TangentSpace P p) :=
    IsContMDiffRiemannianBundle.of_le (n:=ω) (by simp)
  obtain ⟨R, ch, hv0, hD0, hM0, hmap0, hanti, hlaw, hB1, hB2⟩ :=
    AntipodalChange.antipodal_change G A
  have hv : ∀ u, ((sv (R u) : Lp ℝ 2 mu0) : Space → ℝ) =ᵐ[mu0]
      fun p => (sv u : Space → ℝ) (Antipodal.antipodal p) := fun u => hv0 u
  have hmap : ∀ x, ch.map x = Antipodal.antipodal x := fun x => hmap0 x
  have hfun : (ch.map : Space → Space) = fun x => Antipodal.antipodal x := funext hmap
  have hA : MeasurePreserving (fun x => Antipodal.antipodal x) mu0 mu0 := by
    have h := ch.preserving
    rwa [hfun] at h
  -- value law of the fourth iterate
  have h4 : ∀ u, ((sv (R (R (R (R u)))) : Lp ℝ 2 mu0) : Space → ℝ) =ᵐ[mu0]
      fun p => (sv u : Space → ℝ) p := by
    intro u
    have e1 := hv (R (R (R u)))
    have e2 := hA.quasiMeasurePreserving.ae_eq_comp (hv (R (R u)))
    have e3 := (hA.comp hA).quasiMeasurePreserving.ae_eq_comp (hv (R u))
    have e4 := (hA.comp (hA.comp hA)).quasiMeasurePreserving.ae_eq_comp (hv u)
    filter_upwards [e1, e2, e3, e4] with p q1 q2 q3 q4
    simp only [Function.comp] at q2 q3 q4
    rw [q1, q2, q3, q4, Antipodal.fourth]
  have hR4 : ∀ u, R (R (R (R u))) = u := fun u => by
    have := T3NativeGeneratorAction.eq_smul_of_ae G.group G.disjoint G.projection G.quotient
      G.projection_eq G.localDiffeo HG A (R (R (R (R u)))) u 1
      ((h4 u).trans (Filter.Eventually.of_forall fun p => by simp))
    rwa [one_smul] at this
  have hodd : ∀ u, ((fun p => (sv u : Space → ℝ) (Antipodal.antipodal p)) =ᵐ[mu0]
      fun p => -(sv u : Space → ℝ) p) → R u = -u := fun u hu => by
    have := T3NativeGeneratorAction.law_of_ae G.group G.disjoint G.projection G.quotient
      G.projection_eq G.localDiffeo HG A R _ hv u u (-1)
      (hu.trans (Filter.Eventually.of_forall fun p => by simp))
    rw [this, neg_one_smul]
  refine ⟨R, ch, hv, hD0, hM0, hmap, hanti, hlaw, hB1, hB2, hR4,
    fun w => ⟨R (R (R w)), hR4 w⟩, hodd, ?_, ?_⟩
  · intro J s coef a b c d n κ u hu
    apply hodd
    have e := hA.quasiMeasurePreserving.ae_eq_comp hu
    filter_upwards [e, hu] with p q1 q2
    simp only [Function.comp] at q1
    rw [q1, q2, component_antipodal]
    ring
  · intro trial F htr hinh
    have hsurj : Function.Surjective R := fun w => ⟨R (R (R w)), hR4 w⟩
    have hF : ∀ i, R (F i) = -F i := fun i => by
      have := hinh R hD0 hM0 hsurj (fun _ => -1) id (fun j => by simp [htr j]) i
      rw [this]; simp
    refine ⟨hF, fun D hD i => ?_⟩
    have := hlaw D hD (F i)
    rw [hF i, map_neg] at this
    exact this.symm
end Bolza.AntipodalFrame

run_cmd do
  for n in [``Bolza.AntipodalFrame.map_antipodal,
      ``Bolza.AntipodalFrame.component_antipodal,
      ``Bolza.AntipodalFrame.antipodal_frame] do
    let info ← Lean.getConstInfo n
    if info.type.hasSorry then Lean.throwError m!"{n}: recovery in TYPE"
    if let some value := info.value? then
      if value.hasSorry then Lean.throwError m!"{n}: recovery in VALUE"
#print axioms Bolza.AntipodalFrame.map_antipodal
#print axioms Bolza.AntipodalFrame.component_antipodal
#print axioms Bolza.AntipodalFrame.antipodal_frame
