/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.AntipodalFrame
public import Bolza.GeneratorBeltramiImag
public import Bolza.CharacterIdentityAe
public import Bolza.CharacterPremiseLaws
public import Bolza.NativeBeltramiBounds

/-! The native instance of `CharacterIdentityAe.character_premise_ae`.

On the SAME G, native volume `mu0`, full actual H1, D0n and M0n:

* `generator_surjective`: the H1 map R of `generator_beltrami_change` is the action of
  `generator_action` (same value law, `eq_smul_of_ae`), hence surjective.
* `native_character_premise`: the four changes are the actual ones —
  gX, gZ, gC from `generator_beltrami_change` (reciprocal, negation, cycle; `anti = false`)
  and gA from `antipodal_frame` (`negation ∘ reciprocal ∘ reflection`, `anti = true`).
  ν₁ = `NU` and ν₂ = `I • NU` are the actual real Beltrami bases. Their Beltrami laws
  (`generator_real_bases`, `antipodal_change`), measurability and L∞ bounds
  (`nu_bounds`) are derived. The covector laws of the frame F follow from the trial laws
  through the SAME H1 maps and the inheritance clause of
  `T3NativeCharacterFrame.native_character_frame`.

Remaining explicit inputs: a coefficient map D with `D u =ᵐ raw (grad u)` and `D u ∈ L²`;
trials with the three a.e. generator laws (the form of `native_trial_hypotheses`) and
values a.e. proportional to an actual trial component; a frame F with the inheritance
clause; and the decomposition `hdec` of the direction mu in the two real bases. Not proved:
the trial energy bound `∑ D0n ≤ 3 U m`, `hdec` for the actual family direction, β ≠ 0,
family, WP coverage, any radius or local maximality. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
namespace Bolza.NativeCharacterPremise
open Complex Topology Filter Bundle MeasureTheory
open scoped Manifold ContDiff ComplexConjugate ENNReal
open GluedCurve CurveAtlas GeneratorTransport
open Bolza.Octahedral Bolza.FormPullback Bolza.T3NativeCharacterIdentity

local notation "P" => 𝓘(ℝ,ThinPartFermi.Plane)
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

/-- A linear map with the pullback value law of an actual generator is surjective. -/
theorem generator_surjective (k : Generator) :
    letI : RiemannianBundle (fun p : Space => TangentSpace P p) := gR
    letI : IsContMDiffRiemannianBundle P ω ThinPartFermi.Plane
        (fun p : Space => TangentSpace P p) :=
      ThinPartSourceMetricRegularity.source_analytic_bundle G.projection G.localDiffeo HG
        (LocalMaximalityCurveDensityTransport.sourceCover_surjective G.group G.projection
          G.quotient G.projection_eq)
    letI : IsContMDiffRiemannianBundle P 1 ThinPartFermi.Plane
        (fun p : Space => TangentSpace P p) :=
      IsContMDiffRiemannianBundle.of_le (n:=ω) (by simp)
    ∀ R : H0 →ₗ[ℝ] H0,
      (∀ u, ((sv (R u) : Lp ℝ 2 mu0) : Space → ℝ) =ᵐ[mu0]
        fun p => (sv u : Space → ℝ) (k.homeomorph p)) → Function.Surjective R := by
  letI : RiemannianBundle (fun p : Space => TangentSpace P p) := gR
  letI : IsContMDiffRiemannianBundle P ω ThinPartFermi.Plane
      (fun p : Space => TangentSpace P p) :=
    ThinPartSourceMetricRegularity.source_analytic_bundle G.projection G.localDiffeo HG
      (LocalMaximalityCurveDensityTransport.sourceCover_surjective G.group G.projection
        G.quotient G.projection_eq)
  letI : IsContMDiffRiemannianBundle P 1 ThinPartFermi.Plane
      (fun p : Space => TangentSpace P p) :=
    IsContMDiffRiemannianBundle.of_le (n:=ω) (by simp)
  intro R hR w
  obtain ⟨R', hR', -, -, hs⟩ := T3NativeGeneratorAction.generator_action G A k
  obtain ⟨u, hu⟩ := hs w
  refine ⟨u, ?_⟩
  have h1 : ((sv (R u) : Lp ℝ 2 mu0) : Space → ℝ) =ᵐ[mu0]
      fun p => (1 : ℝ) * (sv (R' u) : Space → ℝ) p :=
    (hR u).trans ((hR' u).symm.trans (Filter.Eventually.of_forall fun p => by simp))
  have h2 := T3NativeGeneratorAction.eq_smul_of_ae G.group G.disjoint G.projection G.quotient
    G.projection_eq G.localDiffeo HG A (R u) (R' u) 1 h1
  rw [h2, one_smul, hu]

/-- The native entry identity for the supplied signed coefficient decomposition. -/
theorem native_character_identity :
    letI : RiemannianBundle (fun p : Space => TangentSpace P p) := gR
    letI : IsContMDiffRiemannianBundle P ω ThinPartFermi.Plane
        (fun p : Space => TangentSpace P p) :=
      ThinPartSourceMetricRegularity.source_analytic_bundle G.projection G.localDiffeo HG
        (LocalMaximalityCurveDensityTransport.sourceCover_surjective G.group G.projection
          G.quotient G.projection_eq)
    letI : IsContMDiffRiemannianBundle P 1 ThinPartFermi.Plane
        (fun p : Space => TangentSpace P p) :=
      IsContMDiffRiemannianBundle.of_le (n:=ω) (by simp)
    ∀ (D : H0 →ₗ[ℝ] (Space → ℂ)), (∀ u, D u =ᵐ[mu0] RAW (GRAD u)) →
    ∀ (hd : ∀ u, MemLp (D u) 2 mu0) (trial F : Fin 3 → H0),
      (∀ i, (fun p => (sv (trial i) : Space → ℝ) (Generator.reciprocal.homeomorph p)) =ᵐ[mu0]
        fun p => turnX i i * (sv (trial i) : Space → ℝ) p) →
      (∀ i, (fun p => (sv (trial i) : Space → ℝ) (Generator.negation.homeomorph p)) =ᵐ[mu0]
        fun p => turnZ i i * (sv (trial i) : Space → ℝ) p) →
      (∀ i, (fun p => (sv (trial i) : Space → ℝ) (Generator.cycle.homeomorph p)) =ᵐ[mu0]
        fun p => (sv (trial (cyc i)) : Space → ℝ) p) →
      (∀ i, ∃ (J : Type) (s : Finset J) (coef : J → ℝ) (a b : J → ℕ) (c d : J → Fin 2)
        (n : Fin 3) (κ : ℝ), ((sv (trial i) : Lp ℝ 2 mu0) : Space → ℝ) =ᵐ[mu0]
          fun p => κ * T3NativeTrialLaws.component s coef a b c d n p) →
      (∀ R : H0 →ₗ[ℝ] H0, (∀ u v, D0n (R u) (R v) = D0n u v) →
        (∀ u v, M0n (R u) (R v) = M0n u v) → Function.Surjective R →
        ∀ (c : Fin 3 → ℝ) (σ : Fin 3 → Fin 3), (∀ i, R (trial i) = c i • trial (σ i)) →
        ∀ i, R (F i) = c i • F (σ i)) →
      ∀ (mu : Space → ℂ) (k : ℝ) (hmu : AEStronglyMeasurable mu mu0)
        (hb : ∀ᵐ p ∂mu0, ‖mu p‖ ≤ k) (x ys : Triple),
      mu = (∑ m, x m • NU m) + (∑ m, ys m • (I • NU m)) →
      ∀ j l, GradientForm.l2Form mu0 D hd mu k hmu hb (F j) (F l) =
        splitting (variation mu0 (I • NU 0) (D (F 0)) (D (F 2))) ys j l := by
  letI : RiemannianBundle (fun p : Space => TangentSpace P p) := gR
  letI : IsContMDiffRiemannianBundle P ω ThinPartFermi.Plane
      (fun p : Space => TangentSpace P p) :=
    ThinPartSourceMetricRegularity.source_analytic_bundle G.projection G.localDiffeo HG
      (LocalMaximalityCurveDensityTransport.sourceCover_surjective G.group G.projection
        G.quotient G.projection_eq)
  letI : IsContMDiffRiemannianBundle P 1 ThinPartFermi.Plane
      (fun p : Space => TangentSpace P p) :=
    IsContMDiffRiemannianBundle.of_le (n:=ω) (by simp)
  intro D hD hd trial F hX hZ hC hAc hinh mu k hmu hb x ys hdec j l
  -- the three actual generator changes and their H1 maps
  obtain ⟨RX, gX, hXv, hXD, hXM, -, hXanti, hXlaw, hXB⟩ :=
    GeneratorBeltramiAction.generator_beltrami_change G A Generator.reciprocal
  obtain ⟨RZ, gZ, hZv, hZD, hZM, -, hZanti, hZlaw, hZB⟩ :=
    GeneratorBeltramiAction.generator_beltrami_change G A Generator.negation
  obtain ⟨RC, gC, hCv, hCD, hCM, -, hCanti, hClaw, hCB⟩ :=
    GeneratorBeltramiAction.generator_beltrami_change G A Generator.cycle
  -- the composite antipodal change
  obtain ⟨RA, gA, -, -, -, -, -, -, hA1, -, -, -, -, hAcomp, hAframe⟩ :=
    AntipodalFrame.antipodal_frame G A
  have hXs := generator_surjective G A Generator.reciprocal RX hXv
  have hZs := generator_surjective G A Generator.negation RZ hZv
  have hCs := generator_surjective G A Generator.cycle RC hCv
  -- trial laws on the SAME maps
  have lX : ∀ i, RX (trial i) = turnX i i • trial i := fun i =>
    T3NativeGeneratorAction.law_of_ae G.group G.disjoint G.projection G.quotient
      G.projection_eq G.localDiffeo HG A RX _ hXv (trial i) (trial i) _ (hX i)
  have lZ : ∀ i, RZ (trial i) = turnZ i i • trial i := fun i =>
    T3NativeGeneratorAction.law_of_ae G.group G.disjoint G.projection G.quotient
      G.projection_eq G.localDiffeo HG A RZ _ hZv (trial i) (trial i) _ (hZ i)
  have lC : ∀ i, RC (trial i) = (fun _ => (1 : ℝ)) i • trial (cyc i) := fun i =>
    T3NativeGeneratorAction.law_of_ae G.group G.disjoint G.projection G.quotient
      G.projection_eq G.localDiffeo HG A RC _ hCv (trial i) (trial (cyc i)) 1
      ((hC i).trans (Filter.Eventually.of_forall fun p => by simp))
  have lA : ∀ i, RA (trial i) = -trial i := fun i => by
    obtain ⟨J, s, coef, a, b, c, d, n, κ, h⟩ := hAc i
    exact hAcomp s coef a b c d n κ (trial i) h
  -- frame laws through the inheritance clause
  have fX : ∀ i, RX (F i) = turnX i i • F (id i) :=
    hinh RX hXD hXM hXs (fun i => turnX i i) id lX
  have fZ : ∀ i, RZ (F i) = turnZ i i • F (id i) :=
    hinh RZ hZD hZM hZs (fun i => turnZ i i) id lZ
  have fC : ∀ i, RC (F i) = (fun _ => (1 : ℝ)) i • F (cyc i) :=
    hinh RC hCD hCM hCs (fun _ => 1) cyc lC
  have fC' : ∀ i, RC (F i) = F (cyc i) := fun i => by rw [fC i, one_smul]
  -- covector laws of the frame
  have hax : ∀ i, gX.covector (D (F i)) =ᵐ[mu0] turnX i i • D (F i) := fun i =>
    CharacterPremiseLaws.covector_frame gX D RX (hXlaw D hD) F (fun i => turnX i i) id fX i
  have haz : ∀ i, gZ.covector (D (F i)) =ᵐ[mu0] turnZ i i • D (F i) := fun i =>
    CharacterPremiseLaws.covector_frame gZ D RZ (hZlaw D hD) F (fun i => turnZ i i) id fZ i
  have hac : ∀ i, gC.covector (D (F i)) =ᵐ[mu0] D (F (cyc i)) := fun i =>
    CharacterPremiseLaws.covector_frame_one gC D RC (hClaw D hD) F cyc fC' i
  have haa : ∀ i, gA.covector (D (F i)) =ᵐ[mu0] -D (F i) :=
    (hAframe trial F lA hinh).2 D hD
  -- Beltrami laws on the real bases
  have hx : ∀ n, gX.beltrami (I • NU n) =ᵐ[mu0] charX n • (I • NU n) := fun n => by
    have h : gX.beltrami (NU n) = ((charX n : ℝ) : ℂ) • NU n := hXB n
    exact CharacterPremiseLaws.beltrami_ae_of_eq gX _ _ _
      (GeneratorBeltramiImag.beltrami_imag_holo gX hXanti _ _ _ h)
  have hz : ∀ n, gZ.beltrami (I • NU n) =ᵐ[mu0] charZ n • (I • NU n) := fun n => by
    have h : gZ.beltrami (NU n) = ((charZ n : ℝ) : ℂ) • NU n := hZB n
    exact CharacterPremiseLaws.beltrami_ae_of_eq gZ _ _ _
      (GeneratorBeltramiImag.beltrami_imag_holo gZ hZanti _ _ _ h)
  have hs0 : Generator.cycle.sign 0 = -1 := by
    first | rfl | simp [Generator.sign, Generator.index]
  have hi0 : Generator.cycle.index 0 = 2 := by
    first | rfl | simp [Generator.sign, Generator.index]
  have hs1 : Generator.cycle.sign 1 = 1 := by
    first | rfl | simp [Generator.sign, Generator.index]
  have hi1 : Generator.cycle.index 1 = 0 := by
    first | rfl | simp [Generator.sign, Generator.index]
  have h0 : gC.beltrami (I • NU 0) =ᵐ[mu0] -(I • NU 2) := by
    have h := hCB 0
    rw [hs0, hi0] at h
    exact CharacterPremiseLaws.beltrami_ae_neg gC _ _
      (GeneratorBeltramiImag.beltrami_imag_holo gC hCanti _ _ _ h)
  have h1 : gC.beltrami (I • NU 1) =ᵐ[mu0] I • NU 0 := by
    have h := hCB 1
    rw [hs1, hi1] at h
    have h' := CharacterPremiseLaws.beltrami_ae_of_eq gC _ _ _
      (GeneratorBeltramiImag.beltrami_imag_holo gC hCanti _ _ _ h)
    rw [one_smul] at h'
    exact h'
  have hA : ∀ n, gA.beltrami (NU n) =ᵐ[mu0] -NU n := fun n =>
    Filter.Eventually.of_forall fun p => congrFun (hA1 n) p
  -- measurability and uniform L∞ bounds
  have e1 : ∀ n, ∃ c : ℝ, ∀ᵐ p ∂mu0, ‖NU n p‖ ≤ c := fun n =>
    (NativeBeltramiBounds.nu_bounds G n).2.1
  have e2 : ∀ n, ∃ c : ℝ, ∀ᵐ p ∂mu0, ‖(I • NU n) p‖ ≤ c := fun n =>
    (NativeBeltramiBounds.nu_bounds G n).2.2.2
  choose c1f hc1 using e1
  choose c2f hc2 using e2
  have hm1 : ∀ n, AEStronglyMeasurable (NU n) mu0 := fun n =>
    (NativeBeltramiBounds.nu_bounds G n).1
  have hm2 : ∀ n, AEStronglyMeasurable (I • NU n) mu0 := fun n =>
    (NativeBeltramiBounds.nu_bounds G n).2.2.1
  have hb1 : ∀ n, ∀ᵐ p ∂mu0, ‖NU n p‖ ≤ ∑ m, |c1f m| := fun n =>
    (hc1 n).mono fun p hp => hp.trans ((le_abs_self _).trans
      (Finset.single_le_sum (fun m _ => abs_nonneg (c1f m)) (Finset.mem_univ n)))
  have hb2 : ∀ n, ∀ᵐ p ∂mu0, ‖(I • NU n) p‖ ≤ ∑ m, |c2f m| := fun n =>
    (hc2 n).mono fun p hp => hp.trans ((le_abs_self _).trans
      (Finset.single_le_sum (fun m _ => abs_nonneg (c2f m)) (Finset.mem_univ n)))
  exact CharacterIdentityAe.l2_character_identity_ae D hd F gX gZ gC gA NU (fun m => I • NU m)
    (∑ m, |c1f m|) (∑ m, |c2f m|) hm1 hb1 hm2 hb2 hx hz h0 h1 hA hax haz hac haa
    x ys mu k hmu hb hdec j l

/-- The native character premise: the actual generator, antipodal and Beltrami data
instantiate `character_premise_ae`. -/
theorem native_character_premise :
    letI : RiemannianBundle (fun p : Space => TangentSpace P p) := gR
    letI : IsContMDiffRiemannianBundle P ω ThinPartFermi.Plane
        (fun p : Space => TangentSpace P p) :=
      ThinPartSourceMetricRegularity.source_analytic_bundle G.projection G.localDiffeo HG
        (LocalMaximalityCurveDensityTransport.sourceCover_surjective G.group G.projection
          G.quotient G.projection_eq)
    letI : IsContMDiffRiemannianBundle P 1 ThinPartFermi.Plane
        (fun p : Space => TangentSpace P p) :=
      IsContMDiffRiemannianBundle.of_le (n:=ω) (by simp)
    ∀ (D : H0 →ₗ[ℝ] (Space → ℂ)), (∀ u, D u =ᵐ[mu0] RAW (GRAD u)) →
    ∀ (hd : ∀ u, MemLp (D u) 2 mu0) (trial F : Fin 3 → H0),
      (∀ i, (fun p => (sv (trial i) : Space → ℝ) (Generator.reciprocal.homeomorph p)) =ᵐ[mu0]
        fun p => turnX i i * (sv (trial i) : Space → ℝ) p) →
      (∀ i, (fun p => (sv (trial i) : Space → ℝ) (Generator.negation.homeomorph p)) =ᵐ[mu0]
        fun p => turnZ i i * (sv (trial i) : Space → ℝ) p) →
      (∀ i, (fun p => (sv (trial i) : Space → ℝ) (Generator.cycle.homeomorph p)) =ᵐ[mu0]
        fun p => (sv (trial (cyc i)) : Space → ℝ) p) →
      (∀ i, ∃ (J : Type) (s : Finset J) (coef : J → ℝ) (a b : J → ℕ) (c d : J → Fin 2)
        (n : Fin 3) (κ : ℝ), ((sv (trial i) : Lp ℝ 2 mu0) : Space → ℝ) =ᵐ[mu0]
          fun p => κ * T3NativeTrialLaws.component s coef a b c d n p) →
      (∀ R : H0 →ₗ[ℝ] H0, (∀ u v, D0n (R u) (R v) = D0n u v) →
        (∀ u v, M0n (R u) (R v) = M0n u v) → Function.Surjective R →
        ∀ (c : Fin 3 → ℝ) (σ : Fin 3 → Fin 3), (∀ i, R (trial i) = c i • trial (σ i)) →
        ∀ i, R (F i) = c i • F (σ i)) →
      ∀ (mu : Space → ℂ) (k : ℝ) (hmu : AEStronglyMeasurable mu mu0)
        (hb : ∀ᵐ p ∂mu0, ‖mu p‖ ≤ k) (η X0 Y : ℝ),
      (η * X0 ≤ Y → ∃ x ys : Triple,
        mu = ∑ m, x m • NU m + ∑ m, ys m • (I • NU m) ∧ ∑ m, ys m ^ 2 = Y ^ 2) →
      η * X0 ≤ Y → ∃ ys : Fin 3 → ℝ,
        (∀ j l, GradientForm.l2Form mu0 D hd mu k hmu hb (F j) (F l) =
          splitting (variation mu0 (I • NU 0) (D (F 0)) (D (F 2))) ys j l) ∧
        ∑ m, ys m ^ 2 = Y ^ 2 := by
  letI : RiemannianBundle (fun p : Space => TangentSpace P p) := gR
  letI : IsContMDiffRiemannianBundle P ω ThinPartFermi.Plane
      (fun p : Space => TangentSpace P p) :=
    ThinPartSourceMetricRegularity.source_analytic_bundle G.projection G.localDiffeo HG
      (LocalMaximalityCurveDensityTransport.sourceCover_surjective G.group G.projection
        G.quotient G.projection_eq)
  letI : IsContMDiffRiemannianBundle P 1 ThinPartFermi.Plane
      (fun p : Space => TangentSpace P p) :=
    IsContMDiffRiemannianBundle.of_le (n:=ω) (by simp)
  intro D hD hd trial F hX hZ hC hAc hinh mu k hmu hb η X0 Y hdec hgate
  obtain ⟨x, ys, hmu', hY⟩ := hdec hgate
  exact ⟨ys,
    native_character_identity G A D hD hd trial F hX hZ hC hAc hinh mu k hmu hb x ys hmu', hY⟩

end Bolza.NativeCharacterPremise

run_cmd do
  for n in [
    ``Bolza.NativeCharacterPremise.generator_surjective,
    ``Bolza.NativeCharacterPremise.native_character_identity,
    ``Bolza.NativeCharacterPremise.native_character_premise] do
    let info ← Lean.getConstInfo n
    if info.type.hasSorry then Lean.throwError m!"{n}: recovery in TYPE"
    if let some value := info.value? then
      if value.hasSorry then Lean.throwError m!"{n}: recovery in VALUE"

#print axioms Bolza.NativeCharacterPremise.generator_surjective
#print axioms Bolza.NativeCharacterPremise.native_character_identity
#print axioms Bolza.NativeCharacterPremise.native_character_premise
