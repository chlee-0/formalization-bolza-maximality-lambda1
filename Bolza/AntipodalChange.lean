/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.ReflectionBeltramiAction
public import Bolza.ChangeComp

/-! The composite antipodal change `gA = negation ∘ reciprocal ∘ reflection`.

The three factors are composed with the generic `ChangeComp.comp`: first the antiholomorphic reflection (`reflection_beltrami_change`), then the half turn `reciprocal`, then the half turn `negation`
(`generator_beltrami_change`). For ONE composite `Change` (anti = true)
and the composite H1 action `R = R_refl ∘ R_rec ∘ R_neg`:

* value law `sv (R u) = sv u ∘ (negation ∘ reciprocal ∘ reflection)` a.e.;
* `D0n` and `M0n` invariance;
* the a.e. covector law `D (R u) = ch.covector (D u)` for every coefficient map `D` with
  `D u =ᵐ raw (grad u)` (`ChangeComp.law_comp`);
* Beltrami signs: `ch.beltrami (ν n) = -ν n` (V₁ odd) and `ch.beltrami (I • ν n) = I • ν n`
  (V₂ even). These are `sign · charX · charZ = -1` and `(-sign) · charX · charZ = 1` for every
  n, with `sign = (1,-1,1)`, `charX = (1,-1,-1)`, `charZ = (-1,-1,1)`.

The V₁ law is the `hA` Beltrami hypothesis of `T3NativeCharacterIdentity.character_identity`
for `nu1 = ν`. Not proved here: the frame law `gA.covector (a i) = -a i` on a character frame,
the character frame instance, β ≠ 0, family, WP coverage or any radius.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace Bolza.AntipodalChange
open Complex Topology Filter Bundle MeasureTheory
open scoped Manifold ContDiff ComplexConjugate ENNReal
open GluedCurve CurveAtlas GeneratorTransport

local notation "P" => 𝓘(ℝ,ThinPartFermi.Plane)

/-- The three sign tables multiply to `-1` on `ν n`. -/
theorem sign_V1 (n : Fin 3) :
    Octahedral.charZ n * (Octahedral.charX n * GlobalReflection.sign n) = -1 := by
  fin_cases n <;> simp [Octahedral.charX, Octahedral.charZ, GlobalReflection.sign]

/-- The three sign tables multiply to `1` on `I • ν n`. -/
theorem sign_V2 (n : Fin 3) :
    Octahedral.charZ n * (Octahedral.charX n * -GlobalReflection.sign n) = 1 := by
  fin_cases n <;> simp [Octahedral.charX, Octahedral.charZ, GlobalReflection.sign]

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

/-- The composite antipodal `Change` with its H1 action, covector law and Beltrami signs. -/
theorem antipodal_change :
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
        fun p => (sv u : Space → ℝ) (Generator.negation.homeomorph
          (Generator.reciprocal.homeomorph (GlobalReflection.homeomorph p)))) ∧
      (∀ u v, D0n (R u) (R v) = D0n u v) ∧ (∀ u v, M0n (R u) (R v) = M0n u v) ∧
      (∀ x, ch.map x = Generator.negation.homeomorph
        (Generator.reciprocal.homeomorph (GlobalReflection.homeomorph x))) ∧ ch.anti = true ∧
      (∀ D : H0 →ₗ[ℝ] (Space → ℂ), (∀ u, D u =ᵐ[mu0] RAW (GRAD u)) →
        ∀ u, D (R u) =ᵐ[mu0] ch.covector (D u)) ∧
      (∀ n : Fin 3, ch.beltrami (NU n) = -NU n) ∧
      ∀ n : Fin 3, ch.beltrami (I • NU n) = I • NU n := by
  letI : RiemannianBundle (fun p : Space => TangentSpace P p) := gR
  letI : IsContMDiffRiemannianBundle P ω ThinPartFermi.Plane
      (fun p : Space => TangentSpace P p) :=
    ThinPartSourceMetricRegularity.source_analytic_bundle G.projection G.localDiffeo HG
      (LocalMaximalityCurveDensityTransport.sourceCover_surjective G.group G.projection
        G.quotient G.projection_eq)
  letI : IsContMDiffRiemannianBundle P 1 ThinPartFermi.Plane
      (fun p : Space => TangentSpace P p) :=
    IsContMDiffRiemannianBundle.of_le (n:=ω) (by simp)
  obtain ⟨Rr, cr, hvr, hD0r, hM0r, -, hmapr, hantir, hlawr, hBr, hBIr⟩ :=
    ReflectionBeltramiAction.reflection_beltrami_change G A
  obtain ⟨Rx, cx, hvx, hD0x, hM0x, hmapx, hantix, hlawx, hBx⟩ :=
    GeneratorBeltramiAction.generator_beltrami_change G A Generator.reciprocal
  obtain ⟨Rz, cz, hvz, hD0z, hM0z, hmapz, hantiz, hlawz, hBz⟩ :=
    GeneratorBeltramiAction.generator_beltrami_change G A Generator.negation
  have hBx' : ∀ n, cx.beltrami (NU n) = ((Octahedral.charX n : ℝ) : ℂ) • NU n := fun n => hBx n
  have hBz' : ∀ n, cz.beltrami (NU n) = ((Octahedral.charZ n : ℝ) : ℂ) • NU n := fun n => hBz n
  have hBIx : ∀ n, cx.beltrami (I • NU n) = ((Octahedral.charX n : ℝ) : ℂ) • (I • NU n) :=
    fun n => GeneratorBeltramiImag.beltrami_imag_holo cx hantix _ _ _ (hBx' n)
  have hBIz : ∀ n, cz.beltrami (I • NU n) = ((Octahedral.charZ n : ℝ) : ℂ) • (I • NU n) :=
    fun n => GeneratorBeltramiImag.beltrami_imag_holo cz hantiz _ _ _ (hBz' n)
  refine ⟨Rr.comp (Rx.comp Rz), ChangeComp.comp (ChangeComp.comp cr cx) cz,
    fun u => ?_, fun u v => ?_, fun u v => ?_, fun x => ?_, ?_, fun D hD u => ?_,
    fun n => ?_, fun n => ?_⟩
  · -- value law
    have a1 := hvr (Rx (Rz u))
    have a2 : (fun p => (sv (Rx (Rz u)) : Space → ℝ) (GlobalReflection.homeomorph p)) =ᵐ[mu0]
        fun p => (sv (Rz u) : Space → ℝ)
          (Generator.reciprocal.homeomorph (GlobalReflection.homeomorph p)) := by
      have h := cr.preserving.quasiMeasurePreserving.ae_eq_comp (hvx (Rz u))
      simpa only [Function.comp_def, hmapr] using h
    have a3 : (fun p => (sv (Rz u) : Space → ℝ)
          (Generator.reciprocal.homeomorph (GlobalReflection.homeomorph p))) =ᵐ[mu0]
        fun p => (sv u : Space → ℝ) (Generator.negation.homeomorph
          (Generator.reciprocal.homeomorph (GlobalReflection.homeomorph p))) := by
      have h := (cx.preserving.comp cr.preserving).quasiMeasurePreserving.ae_eq_comp (hvz u)
      simpa only [Function.comp_def, hmapr, hmapx] using h
    exact a1.trans (a2.trans a3)
  · simp only [LinearMap.comp_apply]; rw [hD0r, hD0x, hD0z]
  · simp only [LinearMap.comp_apply]; rw [hM0r, hM0x, hM0z]
  · rw [ChangeComp.comp_map, ChangeComp.comp_map, hmapr, hmapx, hmapz]
  · rw [ChangeComp.comp_anti, ChangeComp.comp_anti, hantir, hantix, hantiz]; rfl
  · have inner : ∀ w, D (Rr (Rx w)) =ᵐ[mu0] (ChangeComp.comp cr cx).covector (D w) :=
      ChangeComp.law_comp (fun w => D w) Rr Rx cr cx (hlawr D hD) (hlawx D hD)
    exact ChangeComp.law_comp (fun w => D w) (fun w => Rr (Rx w)) Rz
      (ChangeComp.comp cr cx) cz inner (hlawz D hD) u
  · have h1 := ChangeComp.beltrami_comp_sign cr cx (NU n) _ _ (hBr n) (hBx' n)
    have h2 := ChangeComp.beltrami_comp_sign (ChangeComp.comp cr cx) cz (NU n) _ _ h1 (hBz' n)
    rw [h2, sign_V1 n]
    simp
  · have h1 := ChangeComp.beltrami_comp_sign cr cx (I • NU n) _ _ (hBIr n) (hBIx n)
    have h2 := ChangeComp.beltrami_comp_sign (ChangeComp.comp cr cx) cz (I • NU n) _ _ h1
      (hBIz n)
    rw [h2, sign_V2 n]
    simp
end Bolza.AntipodalChange

run_cmd do
  for n in [``Bolza.AntipodalChange.sign_V1,
      ``Bolza.AntipodalChange.sign_V2,
      ``Bolza.AntipodalChange.antipodal_change] do
    let info ← Lean.getConstInfo n
    if info.type.hasSorry then Lean.throwError m!"{n}: recovery in TYPE"
    if let some value := info.value? then
      if value.hasSorry then Lean.throwError m!"{n}: recovery in VALUE"
#print axioms Bolza.AntipodalChange.sign_V1
#print axioms Bolza.AntipodalChange.sign_V2
#print axioms Bolza.AntipodalChange.antipodal_change
