/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.ReflectionChange
public import Bolza.ReflectionBeltramiChart
public import Bolza.GeneratorBeltramiImag

/-! Beltrami action of the actual antiholomorphic reflection on the selected basis.

`ReflectionChange.cell_law_at` uses the unit factor `c = pullPhase (conj D₂)`, where
`D₂ = ReflectionChartTransport.derivative` from the cell chart (i,k) of p to the cell chart
(j₂,l₂) of R p. `ReflectionBeltramiChart.chart_beltrami` is the Beltrami law
in a SAME-SIDE pair (i,k), (i,l). The reflection keeps the side (`GlobalReflection.restriction`),
so such an l exists (`same_side`). The two derivatives differ by the frame multiplier m at R p
(`derivative_change`: `D₂ = m · D₁`), the Beltrami value changes by `conj (|m|/m) ^ 2`
(`beltrami_compatible`), and `frame_cancel` removes m. For the SAME c:

  `conj (ν n (R p)) · conj c ^ 2 = sign n · ν n p`,  `ν n = sourceSelected Cv G.rho n`,

with `GlobalReflection.sign = ![1,-1,1]` (the expected (1,−1,1)).

* `cell_beltrami_at`, `cell_beltrami`, `raw_beltrami`: the accepted reflection cell/raw laws
  with this Beltrami law for ONE phase (accepted `ReflectionChange` unchanged).
* `reflection_beltrami_change`: the `reflection_change` statement plus
  `ch.beltrami (ν n) = sign n • ν n` and `ch.beltrami (I • ν n) = -sign n • (I • ν n)` for
  the SAME `Change` (anti = true), on `MeasurableFrame.canonicalCover`.

Not proved here: the antipodal composite with the half turns, the frame laws on a character
frame, the character frame instance, β ≠ 0, the trial energy bound, family, WP coverage. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace Bolza.ReflectionBeltramiAction
open Complex Topology Filter Bundle MeasureTheory
open scoped Manifold ContDiff ComplexConjugate ENNReal
open GluedCurve CurveAtlas

local notation "P" => 𝓘(ℝ,ThinPartFermi.Plane)
local notation "Ic" => 𝓘(ℝ,ℂ)

/-- The frame multiplier cancels between the Beltrami frame phase and the covector phase. -/
theorem frame_cancel (x m D : ℂ) (hm : m ≠ 0) (hD : D ≠ 0) :
    conj (x * conj ((‖m‖ : ℂ) / m) ^ 2) * conj (GeneratorTransport.pullPhase (conj (m * D))) ^ 2 =
      conj x * conj (GeneratorTransport.pullPhase (conj D)) ^ 2 := by
  have hn : (‖m‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hm
  have hnD : (‖D‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hD
  simp only [GeneratorTransport.pullPhase, map_mul, map_div₀, map_pow, Complex.conj_conj,
    Complex.conj_ofReal, Complex.norm_conj, norm_mul, Complex.ofReal_mul]
  field_simp

/-- The reflection keeps the side: R p lies in a same-side chart. -/
theorem same_side (i : Bool) (k : Kind) (p : Space) (hp : p ∈ (chart i k).source) :
    ∃ l : Kind, GlobalReflection.reflection p ∈ (chart i l).source := by
  rw [chart_source] at hp
  obtain ⟨a, -, rfl⟩ := hp
  obtain ⟨l, hl⟩ := affine_cover (GlobalReflection.affine i a)
  refine ⟨l, ?_⟩
  rw [GlobalReflection.restriction, chart_source]
  exact ⟨GlobalReflection.affine i a, hl, rfl⟩

/-- Two target charts at R p: the reflection derivatives differ by the frame multiplier. -/
theorem derivative_change (i j : Bool) (k l l' : Kind) (p : Space)
    (hp : p ∈ (chart i k).source) (hq : GlobalReflection.reflection p ∈ (chart i l).source)
    (hq' : GlobalReflection.reflection p ∈ (chart j l').source) :
    ReflectionChartTransport.derivative i j k l' (chart i k p) =
      FrameChange.multiplier i j l l' (GlobalReflection.reflection p) *
        ReflectionChartTransport.derivative i i k l (chart i k p) := by
  let v := (LocalConformalFrame.coordinates i k p hp).symm 1
  have h1 := ReflectionChartTransport.differential_formula i j k l' p hp hq' v
  have h2 := ReflectionChartTransport.differential_formula i i k l p hp hq v
  have h3 := FrameChange.coordinates_change i j l l' (GlobalReflection.reflection p) hq hq'
    (ReflectionDifferential.differential p v)
  have hv : LocalConformalFrame.coordinates i k p hp v = 1 :=
    ContinuousLinearEquiv.apply_symm_apply _ 1
  rw [hv, map_one, mul_one] at h1 h2
  rw [h1, h2] at h3
  exact h3

attribute [local instance] T3AxialBaseline.sourcePseudoMetric
  T3AxialBaseline.sourceCharts T3AxialBaseline.sourceManifold

variable (G : WPNativeBolzaEvaluation.Geometry) (Cv : MeasurableFrame.Cover)

/-- The reflection cell covector law and the Beltrami law with ONE explicit unit factor. -/
theorem cell_beltrami_at (p : Space) :
    ∃ c : ℂ, normSq c = 1 ∧ (∀ (V W : ∀ q : Space, TangentSpace Ic q),
      mfderiv Ic Ic GlobalReflection.homeomorph p (W p) = V (GlobalReflection.homeomorph p) →
      LocalMaximalityCurveCoefficient.coefficient Cv G.rho W p =
        conj (LocalMaximalityCurveCoefficient.coefficient Cv G.rho V
          (GlobalReflection.homeomorph p)) * c) ∧
      ∀ n : Fin 3,
        conj (GeneratorTransport.sourceSelected Cv G.rho n (GlobalReflection.homeomorph p)) *
            conj c ^ 2 =
          (GlobalReflection.sign n : ℂ) * GeneratorTransport.sourceSelected Cv G.rho n p := by
  obtain ⟨j1, h1⟩ := Cv.mem_cell p
  have hp : p ∈ (chart (Cv.side j1) (Cv.kind j1)).source := (Cv.cellLift j1 ⟨p, h1⟩).property
  obtain ⟨j2, h2⟩ := Cv.mem_cell (GlobalReflection.homeomorph p)
  have hq2 : GlobalReflection.reflection p ∈ (chart (Cv.side j2) (Cv.kind j2)).source :=
    (Cv.cellLift j2 ⟨GlobalReflection.homeomorph p, h2⟩).property
  refine ⟨GeneratorTransport.pullPhase (conj (ReflectionChartTransport.derivative
      (Cv.side j1) (Cv.side j2) (Cv.kind j1) (Cv.kind j2) (chart (Cv.side j1) (Cv.kind j1) p))),
    ReflectionChartTransport.phase_unit G _ _ _ _ p hp hq2, ?_, ?_⟩
  · intro V W hW
    rw [LocalMaximalityCurveCoefficient.coefficient_of_mem Cv G.rho W h1,
      LocalMaximalityCurveCoefficient.coefficient_of_mem Cv G.rho V h2]
    have H := ReflectionChartTransport.coefficient_law G (Cv.side j1) (Cv.side j2) (Cv.kind j1)
      (Cv.kind j2) p hp hq2 (W p)
    have hW' : mfderiv Ic Ic GlobalReflection.reflection p (W p) =
        V (GlobalReflection.reflection p) := hW
    rw [hW'] at H
    exact H
  · intro n
    obtain ⟨l, hq⟩ := same_side (Cv.side j1) (Cv.kind j1) p hp
    have hD1 := ReflectionChartTransport.derivative_ne_zero G (Cv.side j1) (Cv.side j1)
      (Cv.kind j1) l p hp hq
    have hm := FrameChange.multiplier_ne_zero (Cv.side j1) (Cv.side j2) l (Cv.kind j2)
      (GlobalReflection.reflection p) hq hq2
    have hdc := derivative_change (Cv.side j1) (Cv.side j2) (Cv.kind j1) l (Cv.kind j2) p hp hq hq2
    have hcompat := QuadraticDifferential.beltrami_compatible n G.rho G.compatible G.positive
      (Cv.side j1) (Cv.side j2) l (Cv.kind j2) (GlobalReflection.reflection p) hq hq2
    have hch := ReflectionBeltramiChart.chart_beltrami G n (Cv.side j1) (Cv.kind j1) l p hp hq
    have hfc := frame_cancel
      (QuadraticDifferential.beltrami n G.rho (Cv.side j1) l ⟨GlobalReflection.reflection p, hq⟩)
      (FrameChange.multiplier (Cv.side j1) (Cv.side j2) l (Cv.kind j2) (GlobalReflection.reflection p))
      (ReflectionChartTransport.derivative (Cv.side j1) (Cv.side j1) (Cv.kind j1) l
        (chart (Cv.side j1) (Cv.kind j1) p)) hm hD1
    have e1 : QuadraticDifferential.beltrami n G.rho (Cv.side j2) (Cv.kind j2)
        (Cv.cellLift j2 ⟨GlobalReflection.homeomorph p, h2⟩) =
        QuadraticDifferential.beltrami n G.rho (Cv.side j2) (Cv.kind j2)
          ⟨GlobalReflection.reflection p, hq2⟩ :=
      GeneratorBeltramiAction.beltrami_congr _ _ _ _ _ _ rfl
    have e2 : QuadraticDifferential.beltrami n G.rho (Cv.side j1) (Cv.kind j1)
        (Cv.cellLift j1 ⟨p, h1⟩) =
        QuadraticDifferential.beltrami n G.rho (Cv.side j1) (Cv.kind j1) ⟨p, hp⟩ :=
      GeneratorBeltramiAction.beltrami_congr _ _ _ _ _ _ rfl
    rw [GeneratorTransport.sourceSelected, BeltramiEnergy.selected_of_mem Cv _ h2, BeltramiEnergy.selected_of_mem Cv _ h1, e1, e2,
      hcompat, hdc]
    unfold FrameChange.phase
    rw [hfc]
    exact hch

/-- ONE unit phase function with the reflection cell law and the Beltrami law. -/
theorem cell_beltrami :
    ∃ phase : Space → ℂ, (∀ p, normSq (phase p) = 1) ∧
      (∀ (V W : ∀ q : Space, TangentSpace Ic q) (p : Space),
        mfderiv Ic Ic GlobalReflection.homeomorph p (W p) = V (GlobalReflection.homeomorph p) →
        LocalMaximalityCurveCoefficient.coefficient Cv G.rho W p =
          conj (LocalMaximalityCurveCoefficient.coefficient Cv G.rho V
            (GlobalReflection.homeomorph p)) * phase p) ∧
      ∀ (n : Fin 3) (p : Space),
        conj (GeneratorTransport.sourceSelected Cv G.rho n (GlobalReflection.homeomorph p)) *
            conj (phase p) ^ 2 =
          (GlobalReflection.sign n : ℂ) * GeneratorTransport.sourceSelected Cv G.rho n p := by
  choose c hc1 hc2 hc3 using fun p => cell_beltrami_at G Cv p
  exact ⟨c, hc1, fun V W p h => hc2 p V W h, fun n p => hc3 p n⟩

/-- The exact reflection `raw` law and the Beltrami law for ONE unit phase function. -/
theorem raw_beltrami :
    letI : RiemannianBundle (fun p : Space => TangentSpace P p) :=
      LocalMaximalityModelMetric.bundle (gC := G.metric)
    ∃ c : Space → ℂ, (∀ p, normSq (c p) = 1) ∧
      (∀ (V : Space → ThinPartFermi.Plane) (p : Space),
        LocalMaximalityCurveH1Coefficient.raw Cv G.rho
            (LocalMaximalitySourceIsometryH1.tfield GlobalReflection.homeomorph V) p =
          conj (LocalMaximalityCurveH1Coefficient.raw Cv G.rho V
            (GlobalReflection.homeomorph p)) * c p) ∧
      ∀ (n : Fin 3) (p : Space),
        conj (GeneratorTransport.sourceSelected Cv G.rho n (GlobalReflection.homeomorph p)) *
            conj (c p) ^ 2 =
          (GlobalReflection.sign n : ℂ) * GeneratorTransport.sourceSelected Cv G.rho n p := by
  letI : RiemannianBundle (fun p : Space => TangentSpace P p) :=
    LocalMaximalityModelMetric.bundle (gC := G.metric)
  obtain ⟨c, hc1, hc2, hc3⟩ := cell_beltrami G Cv
  refine ⟨c, hc1, fun V p => ?_, hc3⟩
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
  exact ReflectionChange.real_fwd G p (V (GlobalReflection.homeomorph p))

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

/-- `reflection_change` plus the Beltrami signs on `ν n` and `I • ν n` for the SAME `Change`. -/
theorem reflection_beltrami_change :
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
      (∀ D : H0 →ₗ[ℝ] (Space → ℂ), (∀ u, D u =ᵐ[mu0] RAW (GRAD u)) →
        ∀ u, D (R u) =ᵐ[mu0] ch.covector (D u)) ∧
      (∀ n : Fin 3, ch.beltrami (NU n) = ((GlobalReflection.sign n : ℝ) : ℂ) • NU n) ∧
      ∀ n : Fin 3, ch.beltrami (I • NU n) = ((-GlobalReflection.sign n : ℝ) : ℂ) • (I • NU n) := by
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
  obtain ⟨c, hc1, hc2, hc3⟩ := raw_beltrami G MeasurableFrame.canonicalCover
  let ch : FormPullback.Change mu0 :=
    { map := GlobalReflection.homeomorph.toMeasurableEquiv
      preserving := hmp
      phase := c
      unit := Filter.Eventually.of_forall hc1
      anti := true }
  have hB : ∀ n : Fin 3, ch.beltrami (NU n) = ((GlobalReflection.sign n : ℝ) : ℂ) • NU n := by
    intro n
    funext x
    change conj (NU n (GlobalReflection.homeomorph x)) * conj (c x) ^ 2 =
      ((GlobalReflection.sign n : ℝ) : ℂ) * NU n x
    exact hc3 n x
  refine ⟨LocalMaximalitySourceIsometryH1.action G.group G.disjoint G.projection G.quotient
      G.projection_eq G.localDiffeo HG A GlobalReflection.homeomorph hφ hφs hmp hiso, ch,
    ?_, ?_, ?_, ?_, fun x => rfl, rfl, ?_, hB, fun n =>
      GeneratorBeltramiImag.beltrami_imag_anti ch rfl (NU n) (NU n) _ (hB n)⟩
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

end Bolza.ReflectionBeltramiAction

run_cmd do
  for n in [``Bolza.ReflectionBeltramiAction.frame_cancel,
      ``Bolza.ReflectionBeltramiAction.same_side,
      ``Bolza.ReflectionBeltramiAction.derivative_change,
      ``Bolza.ReflectionBeltramiAction.cell_beltrami_at,
      ``Bolza.ReflectionBeltramiAction.cell_beltrami,
      ``Bolza.ReflectionBeltramiAction.raw_beltrami,
      ``Bolza.ReflectionBeltramiAction.reflection_beltrami_change] do
    let info ← Lean.getConstInfo n
    if info.type.hasSorry then Lean.throwError m!"{n}: recovery in TYPE"
    if let some value := info.value? then
      if value.hasSorry then Lean.throwError m!"{n}: recovery in VALUE"

#print axioms Bolza.ReflectionBeltramiAction.frame_cancel
#print axioms Bolza.ReflectionBeltramiAction.same_side
#print axioms Bolza.ReflectionBeltramiAction.derivative_change
#print axioms Bolza.ReflectionBeltramiAction.cell_beltrami_at
#print axioms Bolza.ReflectionBeltramiAction.cell_beltrami
#print axioms Bolza.ReflectionBeltramiAction.raw_beltrami
#print axioms Bolza.ReflectionBeltramiAction.reflection_beltrami_change
