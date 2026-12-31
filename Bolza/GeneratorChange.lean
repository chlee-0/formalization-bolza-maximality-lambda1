/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.GeneratorRawTransport
public import Bolza.FormPullbackAe
public import Bolza.T3NativeH1Coefficient

/-! The actual generators as `FormPullback.Change` data with the a.e. covector law.

On the SAME geometry G, native volume `mu0`, full H1 and its gradient:

* `generator_change`: for EVERY actual generator k there are the H1 action R
  (`LocalMaximalitySourceIsometryH1.action`, as in `generator_action`: value law, D0n and M0n
  invariance) and a `FormPullback.Change` ch of `mu0` with `ch.map = k.homeomorph`,
  `ch.anti = false` and unit phase, such that for EVERY coefficient map D with
  `D u =ᵐ raw (grad u)` (e.g. `T3NativeH1Coefficient.one_coefficient_map`):
  `D (R u) =ᵐ ch.covector (D u)`.
  Proof: `action_gradient`, `raw_congr_ae`, the exact `GeneratorRawTransport.raw_law`, and
  composition of a.e. equalities with the measure-preserving generator.
* `pulled_form`: hence (`FormPullbackAe.form_invariant_ae`) for EVERY coefficient mu with the
  integrability premises, `form mu0 D (ch.beltrami mu) (R u) (R v) = form mu0 D mu u v`.

This supplies the covector-law hypotheses of `T3NativeCharacterIdentity.character_identity`
for the three actual generators. Not in this file: the Beltrami actions `ch.beltrami (nu k)` on actual
V₁/V₂ bases, the antipodal change, the frame laws of R on a character
frame, and the trial energy bound. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace Bolza.GeneratorChange
open Complex Topology Filter Bundle MeasureTheory
open scoped Manifold ContDiff ComplexConjugate ENNReal
open GluedCurve CurveAtlas GeneratorTransport

local notation "P" => 𝓘(ℝ,ThinPartFermi.Plane)

attribute [local instance] T3AxialBaseline.sourcePseudoMetric
  T3AxialBaseline.sourceCharts T3AxialBaseline.sourceManifold

variable (G : WPNativeBolzaEvaluation.Geometry)
  (A : ThinPartAmbientL2.Cover G.group G.disjoint)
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

/-- Every actual generator: H1 action R and a `Change` with the a.e. covector law. -/
theorem generator_change (k : Generator) :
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
        fun p => (sv u : Space → ℝ) (k.homeomorph p)) ∧
      (∀ u v, D0n (R u) (R v) = D0n u v) ∧ (∀ u v, M0n (R u) (R v) = M0n u v) ∧
      (∀ x, ch.map x = k.homeomorph x) ∧ ch.anti = false ∧
      ∀ D : H0 →ₗ[ℝ] (Space → ℂ), (∀ u, D u =ᵐ[mu0] RAW (GRAD u)) →
        ∀ u, D (R u) =ᵐ[mu0] ch.covector (D u) := by
  letI : RiemannianBundle (fun p : Space => TangentSpace P p) := gR
  letI : IsContMDiffRiemannianBundle P ω ThinPartFermi.Plane
      (fun p : Space => TangentSpace P p) :=
    ThinPartSourceMetricRegularity.source_analytic_bundle G.projection G.localDiffeo HG
      (LocalMaximalityCurveDensityTransport.sourceCover_surjective G.group G.projection
        G.quotient G.projection_eq)
  letI : IsContMDiffRiemannianBundle P 1 ThinPartFermi.Plane
      (fun p : Space => TangentSpace P p) :=
    IsContMDiffRiemannianBundle.of_le (n:=ω) (by simp)
  have hφ : ContMDiff P P ∞ (k.homeomorph : Space → Space) :=
    (T3NativeGeneratorAction.realGenerator G k).contMDiff.of_le le_top
  have hφs : ContMDiff P P ∞ (k.homeomorph.symm : Space → Space) :=
    (T3NativeGeneratorAction.realGenerator G k).symm.contMDiff.of_le le_top
  have hiso : ∀ p (v w : TangentSpace P p),
      @inner ℝ (TangentSpace P (k.homeomorph p)) _
        (mfderiv P P k.homeomorph p v) (mfderiv P P k.homeomorph p w) =
        @inner ℝ (TangentSpace P p) _ v w := fun p v w =>
    T3NativeWPGenerators.metric G k p v w
  have hmp : MeasurePreserving (k.homeomorph : Space → Space) mu0 mu0 :=
    ThinPartSourceSymmetry.measurePreserving G.group G.disjoint G.projection G.quotient
      G.projection_eq G.localDiffeo HG (T3NativeGeneratorAction.realGenerator G k) hiso
  obtain ⟨c, hc1, hc2⟩ := GeneratorRawTransport.raw_law G MeasurableFrame.canonicalCover k
  let ch : FormPullback.Change mu0 :=
    { map := k.homeomorph.toMeasurableEquiv
      preserving := hmp
      phase := c
      unit := Filter.Eventually.of_forall hc1
      anti := false }
  refine ⟨LocalMaximalitySourceIsometryH1.action G.group G.disjoint G.projection G.quotient
      G.projection_eq G.localDiffeo HG A k.homeomorph hφ hφs hmp hiso, ch,
    ?_, ?_, ?_, fun x => rfl, rfl, ?_⟩
  · intro u
    rw [LocalMaximalitySourceIsometryH1.action_value G.group G.disjoint G.projection
      G.quotient G.projection_eq G.localDiffeo HG A k.homeomorph hφ hφs hmp hiso u]
    exact Lp.coeFn_compMeasurePreserving (sv u) hmp
  · exact LocalMaximalitySourceIsometryH1.action_energy G.group G.disjoint G.projection
      G.quotient G.projection_eq G.localDiffeo HG A k.homeomorph hφ hφs hmp hiso
  · exact LocalMaximalitySourceIsometryH1.action_mass G.group G.disjoint G.projection
      G.quotient G.projection_eq G.localDiffeo HG A k.homeomorph hφ hφs hmp hiso
  · intro D hD u
    have h1 := hD (LocalMaximalitySourceIsometryH1.action G.group G.disjoint G.projection
      G.quotient G.projection_eq G.localDiffeo HG A k.homeomorph hφ hφs hmp hiso u)
    have h2 := LocalMaximalityCurveH1Coefficient.raw_congr_ae MeasurableFrame.canonicalCover
      G.rho mu0 _ _ (LocalMaximalitySourceIsometryH1.action_gradient G.group G.disjoint
        G.projection G.quotient G.projection_eq G.localDiffeo HG A k.homeomorph hφ hφs hmp
        hiso u)
    have h3 : RAW (LocalMaximalitySourceIsometryH1.tfield k.homeomorph (GRAD u)) =
        fun p => RAW (GRAD u) (k.homeomorph p) * c p :=
      funext fun p => hc2 (GRAD u) p
    have h4 : (fun p => RAW (GRAD u) (k.homeomorph p)) =ᵐ[mu0]
        fun p => D u (k.homeomorph p) :=
      hmp.quasiMeasurePreserving.ae_eq_comp (hD u).symm
    have h5 : (fun p => RAW (GRAD u) (k.homeomorph p) * c p) =ᵐ[mu0]
        fun p => D u (k.homeomorph p) * c p := by
      filter_upwards [h4] with p hp
      rw [hp]
    refine h1.trans (h2.trans ?_)
    rw [h3]
    refine h5.trans (Filter.Eventually.of_forall fun p => ?_)
    rfl

/-- The pulled first-variation form of every coefficient map D with `D u =ᵐ raw (grad u)`. -/
theorem pulled_form (k : Generator) :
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
      (∀ x, ch.map x = k.homeomorph x) ∧ ch.anti = false ∧
      ∀ D : H0 →ₗ[ℝ] (Space → ℂ), (∀ u, D u =ᵐ[mu0] RAW (GRAD u)) →
      ∀ (mu : Space → ℂ)
        (hint : ∀ u v, Integrable (fun x => (mu x * D u x * D v x).re) mu0)
        (hint' : ∀ u v, Integrable (fun x => (ch.beltrami mu x * D u x * D v x).re) mu0)
        (u v : H0),
        FormPullback.form mu0 D (ch.beltrami mu) hint' (R u) (R v) =
          FormPullback.form mu0 D mu hint u v := by
  obtain ⟨R, ch, -, -, -, hmap, hanti, hlaw⟩ := generator_change G A k
  exact ⟨R, ch, hmap, hanti, fun D hD mu hint hint' u v =>
    FormPullbackAe.form_invariant_ae ch D R mu hint hint' (hlaw D hD) u v⟩

end Bolza.GeneratorChange

run_cmd do
  for n in [``Bolza.GeneratorChange.generator_change,
      ``Bolza.GeneratorChange.pulled_form] do
    let info ← Lean.getConstInfo n
    if info.type.hasSorry then Lean.throwError m!"{n}: recovery in TYPE"
    if let some value := info.value? then
      if value.hasSorry then Lean.throwError m!"{n}: recovery in VALUE"

#print axioms Bolza.GeneratorChange.generator_change
#print axioms Bolza.GeneratorChange.pulled_form
