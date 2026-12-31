/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.GeneratorChange
public import Bolza.ReflectionChartTransport
public import Bolza.T3NativeReflectionAction

/-! The actual antiholomorphic reflection as `FormPullback.Change` data (`anti = true`).

`ReflectionChartTransport.coefficient_law` is the chart-pair law
`localCoefficient (i,k) p v = conj (localCoefficient (j,l) (R p) (dR_p v)) · pullPhase (conj D)`
for ANY chart (i,k) at p and (j,l) at R p. Taking the cell charts of p and of R p:

* `cell_law_at`, `cell_law`: ONE unit phase function with
  `coefficient C G.rho W p = conj (coefficient C G.rho V (R p)) · c p`
  whenever `dR_p (W p) = V (R p)` (`mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ)`).
* `real_fwd`, `raw_law`: the exact `raw` law
  `raw (tfield R V) p = conj (raw V (R p)) · c p` (real/complex bridge as for the generators).
* `reflection_change`: the reflection H1 action R of `T3NativeReflectionAction` (value law,
  D0n/M0n invariance, `R (R u) = u`) and a `FormPullback.Change` ch of the native volume with
  `ch.map = reflection`, `ch.anti = true` and unit phase, such that every coefficient map D
  with `D u =ᵐ raw (grad u)` satisfies `D (R u) =ᵐ ch.covector (D u)`.
* `pulled_form`: `form (ch.beltrami mu) (R u) (R v) = form mu u v` (`form_invariant_ae`).

No isometry, density, measure or regularity premise is supplied. Not proved here: the
Beltrami action of the reflection on `ν n` and `I • ν n`, the antipodal composite, the frame
laws on a character frame, the character frame instance, family, WP coverage or radius. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace Bolza.ReflectionChange
open Complex Topology Filter Bundle MeasureTheory
open scoped Manifold ContDiff ComplexConjugate ENNReal
open GluedCurve CurveAtlas

local notation "P" => 𝓘(ℝ,ThinPartFermi.Plane)
local notation "Ic" => 𝓘(ℝ,ℂ)

attribute [local instance] T3AxialBaseline.sourcePseudoMetric
  T3AxialBaseline.sourceCharts T3AxialBaseline.sourceManifold

variable (G : WPNativeBolzaEvaluation.Geometry) (Cv : MeasurableFrame.Cover)

/-- The cell covector law of the reflection at ONE point (`anti = true`). -/
theorem cell_law_at (p : Space) :
    ∃ c : ℂ, normSq c = 1 ∧ ∀ (V W : ∀ q : Space, TangentSpace Ic q),
      mfderiv Ic Ic GlobalReflection.homeomorph p (W p) = V (GlobalReflection.homeomorph p) →
      LocalMaximalityCurveCoefficient.coefficient Cv G.rho W p =
        conj (LocalMaximalityCurveCoefficient.coefficient Cv G.rho V
          (GlobalReflection.homeomorph p)) * c := by
  obtain ⟨j1, h1⟩ := Cv.mem_cell p
  have hp : p ∈ (chart (Cv.side j1) (Cv.kind j1)).source := (Cv.cellLift j1 ⟨p, h1⟩).property
  obtain ⟨j2, h2⟩ := Cv.mem_cell (GlobalReflection.homeomorph p)
  have hq2 : GlobalReflection.reflection p ∈ (chart (Cv.side j2) (Cv.kind j2)).source :=
    (Cv.cellLift j2 ⟨GlobalReflection.homeomorph p, h2⟩).property
  refine ⟨GeneratorTransport.pullPhase (conj (ReflectionChartTransport.derivative
      (Cv.side j1) (Cv.side j2) (Cv.kind j1) (Cv.kind j2) (chart (Cv.side j1) (Cv.kind j1) p))),
    ReflectionChartTransport.phase_unit G _ _ _ _ p hp hq2, ?_⟩
  intro V W hW
  rw [LocalMaximalityCurveCoefficient.coefficient_of_mem Cv G.rho W h1,
    LocalMaximalityCurveCoefficient.coefficient_of_mem Cv G.rho V h2]
  have H := ReflectionChartTransport.coefficient_law G (Cv.side j1) (Cv.side j2) (Cv.kind j1)
    (Cv.kind j2) p hp hq2 (W p)
  have hW' : mfderiv Ic Ic GlobalReflection.reflection p (W p) =
      V (GlobalReflection.reflection p) := hW
  rw [hW'] at H
  exact H

/-- ONE unit phase function realizes the reflection cell law for all fields. -/
theorem cell_law :
    ∃ phase : Space → ℂ, (∀ p, normSq (phase p) = 1) ∧
      ∀ (V W : ∀ q : Space, TangentSpace Ic q) (p : Space),
        mfderiv Ic Ic GlobalReflection.homeomorph p (W p) = V (GlobalReflection.homeomorph p) →
        LocalMaximalityCurveCoefficient.coefficient Cv G.rho W p =
          conj (LocalMaximalityCurveCoefficient.coefficient Cv G.rho V
            (GlobalReflection.homeomorph p)) * phase p := by
  choose c hc1 hc2 using fun p => cell_law_at G Cv p
  exact ⟨c, hc1, fun V W p h => hc2 p V W h⟩

include G in
/-- Real-plane chain rule for the inverse of the reflection. -/
theorem real_fwd (p : Space) (w : TangentSpace P (GlobalReflection.homeomorph p)) :
    mfderiv P P GlobalReflection.homeomorph p
        (mfderiv P P GlobalReflection.homeomorph.symm (GlobalReflection.homeomorph p) w) = w := by
  have hφ : ContMDiff P P ∞ (GlobalReflection.homeomorph : Space → Space) :=
    (T3NativeWPReflection.realDiffeomorph G).contMDiff.of_le le_top
  have hφs : ContMDiff P P ∞ (GlobalReflection.homeomorph.symm : Space → Space) :=
    (T3NativeWPReflection.realDiffeomorph G).symm.contMDiff.of_le le_top
  have hc := mfderiv_comp_apply_of_eq (GlobalReflection.homeomorph p)
    (hφ.mdifferentiable (by simp) p) (hφs.mdifferentiable (by simp) (GlobalReflection.homeomorph p))
    (GlobalReflection.homeomorph.symm_apply_apply p) w
  have hid : (GlobalReflection.homeomorph ∘ GlobalReflection.homeomorph.symm) = id :=
    funext GlobalReflection.homeomorph.apply_symm_apply
  rw [hid, mfderiv_id] at hc
  exact hc.symm

/-- The exact `raw` covector law of the reflection with ONE unit phase function. -/
theorem raw_law :
    letI : RiemannianBundle (fun p : Space => TangentSpace P p) :=
      LocalMaximalityModelMetric.bundle (gC := G.metric)
    ∃ c : Space → ℂ, (∀ p, normSq (c p) = 1) ∧
      ∀ (V : Space → ThinPartFermi.Plane) (p : Space),
        LocalMaximalityCurveH1Coefficient.raw Cv G.rho
            (LocalMaximalitySourceIsometryH1.tfield GlobalReflection.homeomorph V) p =
          conj (LocalMaximalityCurveH1Coefficient.raw Cv G.rho V
            (GlobalReflection.homeomorph p)) * c p := by
  letI : RiemannianBundle (fun p : Space => TangentSpace P p) :=
    LocalMaximalityModelMetric.bundle (gC := G.metric)
  obtain ⟨c, hc1, hc2⟩ := cell_law G Cv
  refine ⟨c, hc1, fun V p => ?_⟩
  change LocalMaximalityCurveCoefficient.coefficient Cv G.rho
      (fun q => LocalMaximalityModelMetric.tangentEquiv q
        (LocalMaximalitySourceIsometryH1.tfield GlobalReflection.homeomorph V q)) p =
    conj (LocalMaximalityCurveCoefficient.coefficient Cv G.rho
      (fun q => LocalMaximalityModelMetric.tangentEquiv q (V q))
        (GlobalReflection.homeomorph p)) * c p
  apply hc2
  have hb := GeneratorDensityInvariant.bridge GlobalReflection.homeomorph p
    (ReflectionChartTransport.reflection_mdiff p)
    (ReflectionChartTransport.reflection_real_mdiff G p)
    (LocalMaximalitySourceIsometryH1.tfield GlobalReflection.homeomorph V p)
  rw [← hb]
  congr 1
  exact real_fwd G p (V (GlobalReflection.homeomorph p))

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

/-- The reflection: H1 action R and a `Change` with `anti = true` and the a.e. covector law. -/
theorem reflection_change :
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
        fun p => (sv u : Space → ℝ) (GlobalReflection.homeomorph p)) ∧
      (∀ u v, D0n (R u) (R v) = D0n u v) ∧ (∀ u v, M0n (R u) (R v) = M0n u v) ∧
      (∀ u, R (R u) = u) ∧
      (∀ x, ch.map x = GlobalReflection.homeomorph x) ∧ ch.anti = true ∧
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
  have hφ : ContMDiff P P ∞ (GlobalReflection.homeomorph : Space → Space) :=
    (T3NativeWPReflection.realDiffeomorph G).contMDiff.of_le le_top
  have hφs : ContMDiff P P ∞ (GlobalReflection.homeomorph.symm : Space → Space) :=
    (T3NativeWPReflection.realDiffeomorph G).symm.contMDiff.of_le le_top
  have hiso : ∀ p (v w : TangentSpace P p),
      @inner ℝ (TangentSpace P (GlobalReflection.homeomorph p)) _
        (mfderiv P P GlobalReflection.homeomorph p v)
        (mfderiv P P GlobalReflection.homeomorph p w) =
        @inner ℝ (TangentSpace P p) _ v w := fun p v w =>
    T3NativeWPReflection.metric G p v w
  have hmp : MeasurePreserving (GlobalReflection.homeomorph : Space → Space) mu0 mu0 :=
    T3NativeReflectionAction.reflection_measurePreserving G
  have hinv : ∀ p, GlobalReflection.homeomorph (GlobalReflection.homeomorph p) = p :=
    fun p => GlobalReflection.square p
  obtain ⟨c, hc1, hc2⟩ := raw_law G MeasurableFrame.canonicalCover
  let ch : FormPullback.Change mu0 :=
    { map := GlobalReflection.homeomorph.toMeasurableEquiv
      preserving := hmp
      phase := c
      unit := Filter.Eventually.of_forall hc1
      anti := true }
  refine ⟨LocalMaximalitySourceIsometryH1.action G.group G.disjoint G.projection G.quotient
      G.projection_eq G.localDiffeo HG A GlobalReflection.homeomorph hφ hφs hmp hiso, ch,
    ?_, ?_, ?_, ?_, fun x => rfl, rfl, ?_⟩
  · intro u
    rw [LocalMaximalitySourceIsometryH1.action_value G.group G.disjoint G.projection
      G.quotient G.projection_eq G.localDiffeo HG A GlobalReflection.homeomorph hφ hφs hmp
      hiso u]
    exact Lp.coeFn_compMeasurePreserving (sv u) hmp
  · exact LocalMaximalitySourceIsometryH1.action_energy G.group G.disjoint G.projection
      G.quotient G.projection_eq G.localDiffeo HG A GlobalReflection.homeomorph hφ hφs hmp hiso
  · exact LocalMaximalitySourceIsometryH1.action_mass G.group G.disjoint G.projection
      G.quotient G.projection_eq G.localDiffeo HG A GlobalReflection.homeomorph hφ hφs hmp hiso
  · exact LocalMaximalitySourceIsometryH1.action_right_inverse G.group G.disjoint G.projection
      G.quotient G.projection_eq G.localDiffeo HG A GlobalReflection.homeomorph hφ hφs hmp hiso
      GlobalReflection.homeomorph hφ hφs hmp hiso hinv
  · intro D hD u
    have h1 := hD (LocalMaximalitySourceIsometryH1.action G.group G.disjoint G.projection
      G.quotient G.projection_eq G.localDiffeo HG A GlobalReflection.homeomorph hφ hφs hmp
      hiso u)
    have h2 := LocalMaximalityCurveH1Coefficient.raw_congr_ae MeasurableFrame.canonicalCover
      G.rho mu0 _ _ (LocalMaximalitySourceIsometryH1.action_gradient G.group G.disjoint
        G.projection G.quotient G.projection_eq G.localDiffeo HG A GlobalReflection.homeomorph
        hφ hφs hmp hiso u)
    have h3 : RAW (LocalMaximalitySourceIsometryH1.tfield GlobalReflection.homeomorph (GRAD u)) =
        fun p => conj (RAW (GRAD u) (GlobalReflection.homeomorph p)) * c p :=
      funext fun p => hc2 (GRAD u) p
    have h4 : (fun p => RAW (GRAD u) (GlobalReflection.homeomorph p)) =ᵐ[mu0]
        fun p => D u (GlobalReflection.homeomorph p) :=
      hmp.quasiMeasurePreserving.ae_eq_comp (hD u).symm
    have h5 : (fun p => conj (RAW (GRAD u) (GlobalReflection.homeomorph p)) * c p) =ᵐ[mu0]
        fun p => conj (D u (GlobalReflection.homeomorph p)) * c p := by
      filter_upwards [h4] with p hp
      rw [hp]
    refine h1.trans (h2.trans ?_)
    rw [h3]
    refine h5.trans (Filter.Eventually.of_forall fun p => ?_)
    rfl

/-- The pulled first-variation form of every coefficient map D with `D u =ᵐ raw (grad u)`. -/
theorem pulled_form :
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
      (∀ x, ch.map x = GlobalReflection.homeomorph x) ∧ ch.anti = true ∧
      ∀ D : H0 →ₗ[ℝ] (Space → ℂ), (∀ u, D u =ᵐ[mu0] RAW (GRAD u)) →
      ∀ (mu : Space → ℂ)
        (hint : ∀ u v, Integrable (fun x => (mu x * D u x * D v x).re) mu0)
        (hint' : ∀ u v, Integrable (fun x => (ch.beltrami mu x * D u x * D v x).re) mu0)
        (u v : H0),
        FormPullback.form mu0 D (ch.beltrami mu) hint' (R u) (R v) =
          FormPullback.form mu0 D mu hint u v := by
  obtain ⟨R, ch, -, -, -, -, hmap, hanti, hlaw⟩ := reflection_change G A
  exact ⟨R, ch, hmap, hanti, fun D hD mu hint hint' u v =>
    FormPullbackAe.form_invariant_ae ch D R mu hint hint' (hlaw D hD) u v⟩

end Bolza.ReflectionChange

run_cmd do
  for n in [``Bolza.ReflectionChange.cell_law_at,
      ``Bolza.ReflectionChange.cell_law,
      ``Bolza.ReflectionChange.real_fwd,
      ``Bolza.ReflectionChange.raw_law,
      ``Bolza.ReflectionChange.reflection_change,
      ``Bolza.ReflectionChange.pulled_form] do
    let info ← Lean.getConstInfo n
    if info.type.hasSorry then Lean.throwError m!"{n}: recovery in TYPE"
    if let some value := info.value? then
      if value.hasSorry then Lean.throwError m!"{n}: recovery in VALUE"

#print axioms Bolza.ReflectionChange.cell_law_at
#print axioms Bolza.ReflectionChange.cell_law
#print axioms Bolza.ReflectionChange.real_fwd
#print axioms Bolza.ReflectionChange.raw_law
#print axioms Bolza.ReflectionChange.reflection_change
#print axioms Bolza.ReflectionChange.pulled_form
