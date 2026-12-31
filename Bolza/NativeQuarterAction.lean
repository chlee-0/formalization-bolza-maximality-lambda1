/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.NativeQuarterCovariance
public import Bolza.NativeQuarterH1Change

/-! The quarter-turn `Action`.

* `quarter_change_full`: one H1 action `R` of `Q = GlobalQuarter.homeomorph` and one change of
  frame `ch` with all the laws together: `ch.map = Q`, `ch.anti = false`, the value law, `D0n`
  and `M0n` invariance, surjectivity, the Beltrami law of `NativeQuarterSource` and the gradient
  (covector) law. It is the construction of `T3NativeQuarter.quarter_action` and
  `NativeQuarterH1Change.quarter_h1_change` with the same `LocalMaximalitySourceIsometryH1.action`.
* `native_quarter_with_trial`: the quarter-turn `Action` on the trial columns, with the frame pair
  `(framePerm, frameSign)` and the direction map `signedDirection dirPerm dirSign dirSign`, and
  `a.changeOfFrame.map = Q`. The only premise is the quarter value law of the trial,
  `ev (trial i) ∘ Q =ᵐ frameSign i · ev (trial (framePerm i))`, in the form of
  `native_generator_with_trial`. The coefficient law uses `pull_sphere` with the Beltrami law; the
  corrector law uses `correctorValue_quarter`. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.NativeQuarterAction

open GluedCurve MeasureTheory Complex TraceQuadSlot FormPullback Bundle
open GeneratorTransport NativeDirectionalEnergy NativeTraceCovariance NativeQuarterCovariance
open scoped BigOperators ENNReal Manifold ContDiff ComplexConjugate

attribute [local instance] T3AxialBaseline.sourcePseudoMetric
  T3AxialBaseline.sourceCharts T3AxialBaseline.sourceManifold

local notation "P" => 𝓘(ℝ, ThinPartFermi.Plane)
local notation "Q" => GlobalQuarter.homeomorph
variable (G : WPNativeBolzaEvaluation.Geometry)
variable (A : ThinPartAmbientL2.Cover G.group G.disjoint)
local notation "gR" => LocalMaximalityModelMetric.bundle (gC := G.metric)
local notation "HG" => LocalMaximalityCurveDensityRegularity.cover_isometry
  G.metric G.projection G.localDiffeo G.pullback
local notation "H0" => ThinPartSourceH1.ScalarH1 G.group G.disjoint G.projection G.quotient
  G.projection_eq G.localDiffeo HG A
local notation "mu0" => ThinPartSourceVolume.metricVolume G.group G.disjoint G.quotient
local notation "sv" => ThinPartSourceH1.value G.group G.disjoint G.projection G.quotient
  G.projection_eq G.localDiffeo HG A
local notation "ev" => (fun u : H0 => (sv u : Space → ℝ))
local notation "GRAD" => ThinPartSourceH1.gradient G.group G.disjoint G.projection G.quotient
  G.projection_eq G.localDiffeo HG A
local notation "RAW" => LocalMaximalityCurveH1Coefficient.raw MeasurableFrame.canonicalCover G.rho
local notation "NU" => GeneratorTransport.sourceSelected MeasurableFrame.canonicalCover G.rho
local notation "D0n" => LocalMaximalitySourceRayleigh.energyForm G.group G.disjoint
  G.projection G.quotient G.projection_eq G.localDiffeo HG A
local notation "M0n" => LocalMaximalitySourceRayleigh.massForm G.group G.disjoint
  G.projection G.quotient G.projection_eq G.localDiffeo HG A
local notation "reg" => ThinPartSourceMetricRegularity.source_analytic_bundle G.projection
  G.localDiffeo HG (LocalMaximalityCurveDensityTransport.sourceCover_surjective G.group
    G.projection G.quotient G.projection_eq)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 16384 in
set_option backward.isDefEq.respectTransparency false in
/-- One quarter-turn H1 action and change of frame with all the laws of an `Action`. -/
theorem quarter_change_full :
    letI : RiemannianBundle (fun p : Space => TangentSpace P p) := gR
    letI : IsContMDiffRiemannianBundle P ω ThinPartFermi.Plane
      (fun p : Space => TangentSpace P p) := reg
    letI : IsContMDiffRiemannianBundle P 1 ThinPartFermi.Plane
      (fun p : Space => TangentSpace P p) := IsContMDiffRiemannianBundle.of_le (n := ω) (by simp)
    ∃ (R : H0 →ₗ[ℝ] H0) (ch : FormPullback.Change mu0),
      (∀ p, ch.map p = Q p) ∧ ch.anti = false ∧
      (∀ u, ((sv (R u) : Lp ℝ 2 mu0) : Space → ℝ) =ᵐ[mu0]
        fun p => (sv u : Space → ℝ) (Q p)) ∧
      (∀ u v, D0n (R u) (R v) = D0n u v) ∧ (∀ u v, M0n (R u) (R v) = M0n u v) ∧
      Function.Surjective R ∧
      (∀ n : Fin 3, ch.beltrami (NU n) =
        (NativeQuarterSource.sourceSign n : ℂ) • NU (NativeQuarterSource.sourceIndex n)) ∧
      (∀ D : H0 →ₗ[ℝ] (Space → ℂ), (∀ u, D u =ᵐ[mu0] RAW (GRAD u)) →
        ∀ u, D (R u) =ᵐ[mu0] ch.covector (D u)) := by
  letI : RiemannianBundle (fun p : Space => TangentSpace P p) := gR
  letI : IsContMDiffRiemannianBundle P ω ThinPartFermi.Plane
      (fun p : Space => TangentSpace P p) := reg
  letI : IsContMDiffRiemannianBundle P 1 ThinPartFermi.Plane
      (fun p : Space => TangentSpace P p) := IsContMDiffRiemannianBundle.of_le (n := ω) (by simp)
  have hφ : ContMDiff P P ∞ (GlobalQuarter.homeomorph : Space → Space) :=
    (T3NativeQuarter.realQuarter G).contMDiff.of_le le_top
  have hφs : ContMDiff P P ∞ (GlobalQuarter.homeomorph.symm : Space → Space) :=
    (T3NativeQuarter.realQuarter G).symm.contMDiff.of_le le_top
  have hiso : ∀ p (v w : TangentSpace P p),
      @inner ℝ (TangentSpace P (GlobalQuarter.homeomorph p)) _
        (mfderiv P P GlobalQuarter.homeomorph p v) (mfderiv P P GlobalQuarter.homeomorph p w) =
        @inner ℝ (TangentSpace P p) _ v w := fun p v w => T3NativeQuarter.metric G p v w
  have hisos : ∀ p (v w : TangentSpace P p),
      @inner ℝ (TangentSpace P (GlobalQuarter.homeomorph.symm p)) _
        (mfderiv P P GlobalQuarter.homeomorph.symm p v)
        (mfderiv P P GlobalQuarter.homeomorph.symm p w) =
        @inner ℝ (TangentSpace P p) _ v w := fun p v w =>
    T3NativeWPCover.metric G T3NativeQuarter.complexDiffeomorph.symm p v w
  have hmp : MeasurePreserving (GlobalQuarter.homeomorph : Space → Space) mu0 mu0 :=
    T3NativeQuarter.quarter_measurePreserving G
  have hmps : MeasurePreserving (GlobalQuarter.homeomorph.symm : Space → Space) mu0 mu0 :=
    ThinPartSourceSymmetry.measurePreserving G.group G.disjoint G.projection G.quotient
      G.projection_eq G.localDiffeo HG (T3NativeQuarter.realQuarter G).symm hisos
  have hφss : ContMDiff P P ∞ (GlobalQuarter.homeomorph.symm.symm : Space → Space) := by
    rw [Homeomorph.symm_symm]
    exact hφ
  obtain ⟨ch, hMap, hAnti, hRaw, hBeltrami⟩ := NativeQuarterChange.quarter_change G
  refine ⟨LocalMaximalitySourceIsometryH1.action G.group G.disjoint G.projection G.quotient
      G.projection_eq G.localDiffeo HG A GlobalQuarter.homeomorph hφ hφs hmp hiso,
    ch, hMap, hAnti, ?_, ?_, ?_, ?_, hBeltrami, ?_⟩
  · intro u
    rw [LocalMaximalitySourceIsometryH1.action_value G.group G.disjoint G.projection
      G.quotient G.projection_eq G.localDiffeo HG A GlobalQuarter.homeomorph hφ hφs hmp hiso u]
    exact Lp.coeFn_compMeasurePreserving (sv u) hmp
  · exact LocalMaximalitySourceIsometryH1.action_energy G.group G.disjoint G.projection
      G.quotient G.projection_eq G.localDiffeo HG A GlobalQuarter.homeomorph hφ hφs hmp hiso
  · exact LocalMaximalitySourceIsometryH1.action_mass G.group G.disjoint G.projection
      G.quotient G.projection_eq G.localDiffeo HG A GlobalQuarter.homeomorph hφ hφs hmp hiso
  · exact LocalMaximalitySourceIsometryH1.action_surjective G.group G.disjoint G.projection
      G.quotient G.projection_eq G.localDiffeo HG A GlobalQuarter.homeomorph hφ hφs hmp hiso
      GlobalQuarter.homeomorph.symm hφs hφss hmps hisos
      (fun p => GlobalQuarter.homeomorph.symm_apply_apply p)
  · intro D hD u
    have hGradient := LocalMaximalitySourceIsometryH1.action_gradient G.group G.disjoint
      G.projection G.quotient G.projection_eq G.localDiffeo HG A GlobalQuarter.homeomorph
      hφ hφs hmp hiso u
    have hRawTransport :=
      LocalMaximalityCurveH1Coefficient.raw_congr_ae MeasurableFrame.canonicalCover G.rho mu0
        _ _ hGradient
    rw [hRaw (GRAD u)] at hRawTransport
    exact (hD _).trans (hRawTransport.trans (ChangeComp.covector_congr_ae ch _ _ (hD u).symm))

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 16384 in
set_option backward.isDefEq.respectTransparency false in
/-- The quarter-turn action on the original trial columns, with its literal pullback map. -/
theorem native_quarter_with_trial_permutation :
    letI : RiemannianBundle (fun p : Space => TangentSpace P p) := gR
    letI : IsContMDiffRiemannianBundle P ω ThinPartFermi.Plane
      (fun p : Space => TangentSpace P p) := reg
    letI : IsContMDiffRiemannianBundle P 1 ThinPartFermi.Plane
      (fun p : Space => TangentSpace P p) := IsContMDiffRiemannianBundle.of_le (n := ω) (by simp)
    ∀ (d : H0 →ₗ[ℝ] (Space → ℂ)), (∀ u, d u =ᵐ[mu0] RAW (GRAD u)) →
    ∀ (trial : Fin 3 → H0)
      (ν : K →ₗ[ℝ] (Fin 3 → ℂ)),
      (∀ q n, ν q n = (q.1 n : ℂ) + I * (q.2 n : ℂ)) →
      (∀ i, (fun p => ev (trial i) (Q p)) =ᵐ[mu0]
        fun p => frameSign i * ev (trial (framePerm i)) p) →
      ∃ a : Action mu0 D0n M0n d ev (fun q => selectedLinear G (ν q))
        trial
        (NativeCorrectorIdentification.frozen G A) (signedDirection dirPerm dirSign dirSign),
      (a.changeOfFrame.map : Space → Space) = Q ∧ a.perm = framePerm := by
  letI : RiemannianBundle (fun p : Space => TangentSpace P p) := gR
  letI : IsContMDiffRiemannianBundle P ω ThinPartFermi.Plane
      (fun p : Space => TangentSpace P p) := reg
  letI : IsContMDiffRiemannianBundle P 1 ThinPartFermi.Plane
      (fun p : Space => TangentSpace P p) := IsContMDiffRiemannianBundle.of_le (n := ω) (by simp)
  intro d hd trial ν hν hTrial
  obtain ⟨R, ch, hmap, hanti, hv, hD, hM, hsur, hB, hgrad⟩ := quarter_change_full G A
  have hmp : MeasurePreserving (GlobalQuarter.homeomorph : Space → Space) mu0 mu0 := by
    have hm := ch.preserving
    rw [show (ch.map : Space → Space) = GlobalQuarter.homeomorph from funext hmap] at hm
    exact hm
  have hT : ∀ i, R (trial i) = frameSign i • trial (framePerm i) := fun i =>
    T3NativeGeneratorAction.law_of_ae G.group G.disjoint G.projection G.quotient
      G.projection_eq G.localDiffeo HG A R _ hv _ _ _ (hTrial i)
  have hBr : ∀ n, ch.beltrami (NU n) = dirSign n • NU (dirPerm n) := by
    intro n
    rw [dirPerm_apply, dirSign_eq, ← CharacterPremiseLaws.smul_ofReal]
    exact hB n
  refine ⟨⟨ch, R, framePerm, frameSign, frameSign_sq, hsur, hD, hM, hgrad d hd,
    ?_, ?_, hT, ?_⟩, funext hmap, rfl⟩
  · intro u
    simpa only [hmap] using hv u
  · intro q
    rw [selected_raw G ν hν, selected_raw G ν hν]
    apply pull_sphere ch dirPerm dirSign dirSign
    · exact hBr
    · intro n
      rw [← CharacterPremiseLaws.smul_ofReal]
      exact GeneratorBeltramiImag.beltrami_imag_holo ch hanti _ _ _
        ((hBr n).trans (CharacterPremiseLaws.smul_ofReal _ _).symm)
  · intro q i
    rw [NativeCorrectorIdentification.uL_eq_corrector,
      NativeCorrectorIdentification.uL_eq_corrector]
    apply T3NativeGeneratorAction.law_of_ae G.group G.disjoint G.projection G.quotient
      G.projection_eq G.localDiffeo HG A R _ hv
    have h := T3Corrector.corrector_ae G A (T3NativeWPUnits.weight G)
      (Real.sqrt (T3NativeWPUnits.weight G) • q.1) i
    have h' := T3Corrector.corrector_ae G A (T3NativeWPUnits.weight G)
      (Real.sqrt (T3NativeWPUnits.weight G) •
        (signedDirection dirPerm dirSign dirSign q).1) (framePerm i)
    filter_upwards [hmp.quasiMeasurePreserving.ae_eq_comp h, h'] with p hp hp'
    change (sv (T3Corrector.corrector G A (T3NativeWPUnits.weight G)
      (Real.sqrt (T3NativeWPUnits.weight G) • q.1) i) : Space → ℝ)
        (GlobalQuarter.homeomorph p) = _ at hp
    rw [hp, hp']
    simp only [Function.comp_apply, T3Corrector.correctorValue_smul, correctorValue_quarter]
    ring

/-- The trial action with its native map. -/
theorem native_quarter_with_trial :
    letI : RiemannianBundle (fun p : Space => TangentSpace P p) := gR
    letI : IsContMDiffRiemannianBundle P ω ThinPartFermi.Plane
      (fun p : Space => TangentSpace P p) := reg
    letI : IsContMDiffRiemannianBundle P 1 ThinPartFermi.Plane
      (fun p : Space => TangentSpace P p) := IsContMDiffRiemannianBundle.of_le (n := ω) (by simp)
    ∀ (d : H0 →ₗ[ℝ] (Space → ℂ)), (∀ u, d u =ᵐ[mu0] RAW (GRAD u)) →
    ∀ (trial : Fin 3 → H0)
      (ν : K →ₗ[ℝ] (Fin 3 → ℂ)),
      (∀ q n, ν q n = (q.1 n : ℂ) + I * (q.2 n : ℂ)) →
      (∀ i, (fun p => ev (trial i) (Q p)) =ᵐ[mu0]
        fun p => frameSign i * ev (trial (framePerm i)) p) →
      ∃ a : Action mu0 D0n M0n d ev (fun q => selectedLinear G (ν q))
        trial
        (NativeCorrectorIdentification.frozen G A) (signedDirection dirPerm dirSign dirSign),
      (a.changeOfFrame.map : Space → Space) = Q := by
  letI : RiemannianBundle (fun p : Space => TangentSpace P p) := gR
  letI : IsContMDiffRiemannianBundle P ω ThinPartFermi.Plane
      (fun p : Space => TangentSpace P p) := reg
  letI : IsContMDiffRiemannianBundle P 1 ThinPartFermi.Plane
      (fun p : Space => TangentSpace P p) := IsContMDiffRiemannianBundle.of_le (n := ω) (by simp)
  intro d hd trial ν hν hTrial
  obtain ⟨a, hMap, _⟩ := native_quarter_with_trial_permutation G A d hd trial ν hν hTrial
  exact ⟨a, hMap⟩

end Bolza.NativeQuarterAction

#print axioms Bolza.NativeQuarterAction.quarter_change_full
#print axioms Bolza.NativeQuarterAction.native_quarter_with_trial

#print axioms Bolza.NativeQuarterAction.native_quarter_with_trial_permutation
