/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.GlobalQuarter
public import Bolza.T3NativeTrialLaws

/-! Analyticity, native lift and H1 action of the actual quarter turn `x ↦ i x`.

The quarter turn is `GlobalQuarter.homeomorph`. It keeps each affine copy:
`(x, y) ↦ (i x, ζ y)` in copy `false`, `(u, v) ↦ (−i u, i ζ v)` in copy `true`.

Chart part (same method as `GlobalNegation.coordinate_analytic` and
`T3NativeWPGenerators.contMDiff`):
* `coordinate_analytic`: the chart expression `chart i l ∘ quarter ∘ (chart i k).symm` is
  complex analytic on its exact open domain, including the ramified chart centers.
* `chart_cover`: at every actual chart parameter some target chart of the same copy applies.
* `contMDiff`, `symm_contMDiff`, `complexDiffeomorph`: the quarter turn is a complex analytic
  diffeomorphism of the actual compact curve. The inverse is `negation² ∘ quarter³`
  (`negation² = hyperelliptic`, `GlobalNegation.square`).

Native part, on the SAME G, native volume `metricVolume`, full actual H1, D0n and M0n:
* `metric`: the SAME-G metric is preserved (derived from the native hyperbolic lift and
  Schwarz rigidity, `T3NativeWPCover.metric`; no isometry premise).
* `native_measurePreserving`: the real atlas volume is preserved.
* `realQuarter`, `quarter_measurePreserving`: real analytic diffeomorphism and preservation of
  the native volume `μN`.
* `quarter_action`: a linear map R on the full H1 space with
  `value (R u) =ᵐ value u ∘ quarter`, D0n and M0n invariance, and surjectivity.

Trial part:
* `basis_quarter`, `trial_quarter`: the literal trial triple satisfies
  `trial (quarter p) = (t₀, −t₂, t₁)` where `t = trial p` (the same odd signed permutation as the
  coordinate law).
* `component_quarter_zero/one/two`, `square_sum_quarter`: the component laws and the
  invariance of `∑ₙ componentₙ²`.

Not proved here: the energy-density transport of the trial triple under the quarter turn, the
explicit words for all 48 labels, the null walls, the 48-chamber identity for the actual
`∑ M0n`/`∑ D0n`, the chamber/record identification, family, WP coverage, radius or local
maximality. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768
set_option backward.isDefEq.respectTransparency false
namespace Bolza.T3NativeQuarter
open Complex Set Topology Filter Bundle MeasureTheory
open scoped ContDiff Manifold UpperHalfPlane ENNReal InnerProductSpace
open GluedCurve CurveAtlas GeneratorTransport

attribute [local instance] T3AxialBaseline.sourcePseudoMetric
  T3AxialBaseline.sourceCharts T3AxialBaseline.sourceManifold
local notation "CC" => 𝓘(ℂ,ℂ)
local notation "P" => 𝓘(ℝ,ThinPartFermi.Plane)

section Chart

theorem ambient_analytic (i : Bool) (p : ℂ × ℂ) :
    ContDiffAt ℂ ω (GlobalQuarter.ambient i) p :=
  (contDiffAt_const.mul contDiffAt_fst).prodMk (contDiffAt_const.mul contDiffAt_snd)

/-- Source target plus actual target membership in the same copy. -/
def coordinateDomain (i : Bool) (k l : Kind) : Set ℂ :=
  {w | w ∈ (chart i k).target ∧ GlobalQuarter.quarter ((chart i k).symm w) ∈ (chart i l).source}

def coordinateMap (i : Bool) (k l : Kind) (w : ℂ) : ℂ :=
  chart i l (GlobalQuarter.quarter ((chart i k).symm w))

theorem coordinateDomain_open (i : Bool) (k l : Kind) : IsOpen (coordinateDomain i k l) := by
  apply isOpen_iff_mem_nhds.mpr
  intro w hw
  have hc : ContinuousAt (fun z => GlobalQuarter.quarter ((chart i k).symm z)) w :=
    GlobalQuarter.quarter.continuous.continuousAt.comp
      ((chart i k).continuousOn_symm.continuousAt ((chart i k).open_target.mem_nhds hw.1))
  exact Filter.inter_mem ((chart i k).open_target.mem_nhds hw.1)
    (hc.eventually ((chart i l).open_source.mem_nhds hw.2))

theorem coordinate_data (i : Bool) (k l : Kind) (w : ℂ) (hw : w ∈ coordinateDomain i k l) :
    w ∈ parameters k ∧ ∃ b : Affine, b ∈ locus l ∧
      inclusion i b = GlobalQuarter.quarter ((chart i k).symm w) ∧
      b.val = GlobalQuarter.ambient i (parameter k w) := by
  have hw0 : w ∈ parameters k := by
    have h := hw.1
    change w ∈ (chart i k).target at h
    rwa [chart_target] at h
  obtain ⟨b, hb, he⟩ := (show GlobalQuarter.quarter ((chart i k).symm w) ∈ inclusion i '' locus l by
    rw [← chart_source]; exact hw.2)
  let a : Affine := ⟨parameter k w, parameter_on_curve k w hw0⟩
  have hR : GlobalQuarter.quarter ((chart i k).symm w) = inclusion i (GlobalQuarter.affine i a) := by
    rw [chart_inverse i k w hw0]
    exact GlobalQuarter.restriction i a
  have hab := inclusion_injective i (he.trans hR)
  exact ⟨hw0, b, hb, he, congrArg Subtype.val hab⟩

theorem coordinate_formula (i : Bool) (k l : Kind) (w : ℂ) (hw : w ∈ coordinateDomain i k l) :
    coordinateMap i k l w = coordinate l (GlobalQuarter.ambient i (parameter k w)) := by
  obtain ⟨_, b, hb, he, hv⟩ := coordinate_data i k l w hw
  unfold coordinateMap
  rw [← he, chart_apply]
  exact (affine_at l ⟨b, hb⟩).trans (congrArg (coordinate l) hv)

/-- Actual analytic coordinate expression on its exact open domain. -/
theorem coordinate_analytic (i : Bool) (k l : Kind) :
    ContDiffOn ℂ ω (coordinateMap i k l) (coordinateDomain i k l) := by
  have h : ContDiffOn ℂ ω (fun z => coordinate l (GlobalQuarter.ambient i (parameter k z)))
      (coordinateDomain i k l) := by
    intro w hw
    obtain ⟨hw0, b, hb, _, hv⟩ := coordinate_data i k l w hw
    have hc := analytic_coordinate l b hb
    rw [hv] at hc
    exact (ContDiffAt.comp (g := coordinate l) (f := fun z => GlobalQuarter.ambient i (parameter k z))
      w hc (ContDiffAt.comp (g := GlobalQuarter.ambient i) (f := parameter k) w
        (ambient_analytic i (parameter k w)) (analytic_parameter k w hw0))).contDiffWithinAt
  exact h.congr (fun w hw => coordinate_formula i k l w hw)

/-- A target chart of the same copy exists at every actual source parameter. -/
theorem chart_cover (i : Bool) (k : Kind) (w : ℂ) (hw : w ∈ parameters k) :
    ∃ l, w ∈ coordinateDomain i k l := by
  let a : Affine := ⟨parameter k w, parameter_on_curve k w hw⟩
  obtain ⟨l,hl⟩ := affine_cover (GlobalQuarter.affine i a)
  refine ⟨l,?_,?_⟩
  · rwa [chart_target]
  · rw [chart_inverse i k w hw, GlobalQuarter.restriction, chart_source]
    exact ⟨_,hl,rfl⟩

/-- The quarter turn is complex analytic at every actual point, including ramified centers. -/
theorem contMDiff : ContMDiff CC CC ω (GlobalQuarter.homeomorph : Space → Space) := by
  intro p
  obtain ⟨i,k,hp⟩ := CurveAtlas.cover p
  have hw : chart i k p ∈ parameters k := by
    have h := (chart i k).map_source hp
    rwa [chart_target] at h
  obtain ⟨l,hd⟩ := chart_cover i k (chart i k p) hw
  have ht : GlobalQuarter.homeomorph p ∈ (chart i l).source := by
    have h := hd.2
    rw [(chart i k).left_inv hp] at h
    exact h
  apply WPNativeComplexCover.manifold_of_expression (GlobalQuarter.homeomorph : Space → Space)
    (chart i k) (chart_mem i k) (chart i l) (chart_mem i l) p hp ht
    GlobalQuarter.homeomorph.continuous.continuousAt
  exact ((coordinate_analytic i k l) _ hd).contDiffAt ((coordinateDomain_open i k l).mem_nhds hd)

/-- The literal inverse `hyperelliptic ∘ quarter³`, with `hyperelliptic = negation²`. -/
theorem symm_eq :
    (GlobalQuarter.homeomorph.symm : Space → Space) = fun p =>
      Generator.negation.homeomorph (Generator.negation.homeomorph
        (GlobalQuarter.homeomorph (GlobalQuarter.homeomorph (GlobalQuarter.homeomorph p)))) := by
  funext p
  exact (GlobalNegation.square (GlobalQuarter.homeomorph (GlobalQuarter.homeomorph
    (GlobalQuarter.homeomorph p)))).symm

theorem symm_contMDiff : ContMDiff CC CC ω (GlobalQuarter.homeomorph.symm : Space → Space) := by
  have hN := T3NativeWPGenerators.contMDiff .negation
  have hQ := contMDiff
  rw [symm_eq]
  exact hN.comp (hN.comp (hQ.comp (hQ.comp hQ)))

def complexDiffeomorph : Diffeomorph CC CC Space Space ω where
  toEquiv := GlobalQuarter.homeomorph.toEquiv
  contMDiff_toFun := contMDiff
  contMDiff_invFun := symm_contMDiff

theorem complexDiffeomorph_apply (p : Space) :
    complexDiffeomorph p = GlobalQuarter.homeomorph p := rfl

end Chart

section Trial

theorem component_swap (a b : ℕ) (c d : Fin 2) (x y z : ℝ) :
    EquivariantTrial.component a b c d x y z = EquivariantTrial.component a b c d y x z := by
  unfold EquivariantTrial.component
  rw [mul_comm (x ^ 2) (y ^ 2), mul_comm (Real.sqrt (1 - x ^ 2)) (Real.sqrt (1 - y ^ 2))]

/-- Every literal axial term transforms by the odd signed permutation `(v₀, −v₂, v₁)`. -/
theorem basis_quarter (a b : ℕ) (c d : Fin 2) (v : Octahedral.Triple) :
    EquivariantTrial.basis a b c d ![v 0, -v 2, v 1] =
      ![EquivariantTrial.basis a b c d v 0, -EquivariantTrial.basis a b c d v 2,
        EquivariantTrial.basis a b c d v 1] := by
  have h0 : EquivariantTrial.component a b c d (-v 2) (v 1) (v 0) =
      EquivariantTrial.component a b c d (v 1) (v 2) (v 0) := by
    rw [(EquivariantTrial.component_signs a b c d (v 2) (v 1) (v 0)).1, component_swap]
  have h1 : EquivariantTrial.component a b c d (v 1) (v 0) (-v 2) =
      -EquivariantTrial.component a b c d (v 0) (v 1) (v 2) := by
    rw [(EquivariantTrial.component_signs a b c d (v 1) (v 0) (v 2)).2.2, component_swap]
  have h2 : EquivariantTrial.component a b c d (v 0) (-v 2) (v 1) =
      EquivariantTrial.component a b c d (v 2) (v 0) (v 1) := by
    rw [(EquivariantTrial.component_signs a b c d (v 0) (v 2) (v 1)).2.1, component_swap]
  ext n
  fin_cases n
  · simpa [EquivariantTrial.basis] using h0
  · simpa [EquivariantTrial.basis] using h1
  · simpa [EquivariantTrial.basis] using h2

/-- The literal trial triple under the actual quarter turn. -/
theorem trial_quarter {J : Type*} (s : Finset J) (coef : J → ℝ)
    (a b : J → ℕ) (c d : J → Fin 2) (p : Space) :
    EquivariantTrial.trial s coef a b c d (GlobalQuarter.homeomorph p) =
      ![EquivariantTrial.trial s coef a b c d p 0, -EquivariantTrial.trial s coef a b c d p 2,
        EquivariantTrial.trial s coef a b c d p 1] := by
  unfold EquivariantTrial.trial
  change (fun n => ∑ j ∈ s, coef j * EquivariantTrial.basis (a j) (b j) (c j) (d j)
    (SphereGeneratorAction.coordinates (GlobalQuarter.quarter p)) n) = _
  rw [GlobalQuarter.coordinate_law]
  simp only [basis_quarter (v := SphereGeneratorAction.coordinates p)]
  ext n
  fin_cases n <;> simp [Finset.sum_neg_distrib, mul_neg]

variable {J : Type*} (s : Finset J) (coef : J → ℝ) (a b : J → ℕ) (c d : J → Fin 2)

theorem component_quarter_zero (p : Space) :
    T3NativeTrialLaws.component s coef a b c d 0 (GlobalQuarter.homeomorph p) =
      T3NativeTrialLaws.component s coef a b c d 0 p := by
  unfold T3NativeTrialLaws.component
  rw [trial_quarter]
  simp

theorem component_quarter_one (p : Space) :
    T3NativeTrialLaws.component s coef a b c d 1 (GlobalQuarter.homeomorph p) =
      -T3NativeTrialLaws.component s coef a b c d 2 p := by
  unfold T3NativeTrialLaws.component
  rw [trial_quarter]
  simp

theorem component_quarter_two (p : Space) :
    T3NativeTrialLaws.component s coef a b c d 2 (GlobalQuarter.homeomorph p) =
      T3NativeTrialLaws.component s coef a b c d 1 p := by
  unfold T3NativeTrialLaws.component
  rw [trial_quarter]
  simp

/-- The summed mass density `∑ₙ componentₙ²` is invariant under the quarter turn. -/
theorem square_sum_quarter (p : Space) :
    ∑ n : Fin 3, T3NativeTrialLaws.component s coef a b c d n (GlobalQuarter.homeomorph p) ^ 2 =
      ∑ n : Fin 3, T3NativeTrialLaws.component s coef a b c d n p ^ 2 := by
  rw [Fin.sum_univ_three, Fin.sum_univ_three, component_quarter_zero, component_quarter_one,
    component_quarter_two]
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
local notation "D0n" => LocalMaximalitySourceRayleigh.energyForm G.group G.disjoint
  G.projection G.quotient G.projection_eq G.localDiffeo HG A
local notation "M0n" => LocalMaximalitySourceRayleigh.massForm G.group G.disjoint
  G.projection G.quotient G.projection_eq G.localDiffeo HG A

/-- Actual SAME-G metric symmetry of the quarter turn, derived from the native lift. -/
theorem metric (p : Space) (v w : TangentSpace P p) :
    letI := LocalMaximalityModelMetric.bundle (gC:=G.metric)
    inner ℝ (mfderiv P P GlobalQuarter.homeomorph p v)
      (mfderiv P P GlobalQuarter.homeomorph p w) = inner ℝ v w := by
  letI := LocalMaximalityModelMetric.bundle (gC:=G.metric)
  exact T3NativeWPCover.metric G complexDiffeomorph p v w

/-- The independently defined native real atlas volume is preserved. -/
theorem native_measurePreserving :
    MeasurePreserving (GlobalQuarter.homeomorph : Space → Space)
      (LocalMaximalityCurveModelVolume.realAtlasVolume G.metric)
      (LocalMaximalityCurveModelVolume.realAtlasVolume G.metric) :=
  T3NativeWPCover.native_measurePreserving G complexDiffeomorph

/-- The real analytic diffeomorphism on the SAME point map, from the native lift. -/
def realQuarter : Diffeomorph P P Space Space ω :=
  ThinPartHolomorphicSource.realDiffeomorph G.projection (T3NativeWPCover.covering G)
    (T3NativeWPCover.surjective G) (T3NativeWPCover.complex_localDiffeo G) G.localDiffeo
    complexDiffeomorph

theorem realQuarter_apply (p : Space) : realQuarter G p = GlobalQuarter.homeomorph p := rfl

/-- The native volume `μN` is preserved by the actual quarter turn. -/
theorem quarter_measurePreserving :
    letI : RiemannianBundle (fun p : Space => TangentSpace P p) := gR
    MeasurePreserving (GlobalQuarter.homeomorph : Space → Space) μN μN := by
  letI : RiemannianBundle (fun p : Space => TangentSpace P p) := gR
  exact ThinPartSourceSymmetry.measurePreserving G.group G.disjoint G.projection G.quotient
    G.projection_eq G.localDiffeo HG (realQuarter G) (fun p v w => metric G p v w)

/-- The H1 action of the actual quarter turn: pullback value law, D0n/M0n invariance and
surjectivity on the full actual H1 space. -/
theorem quarter_action :
    letI : RiemannianBundle (fun p : Space => TangentSpace P p) := gR
    letI : IsContMDiffRiemannianBundle P ω ThinPartFermi.Plane (fun p : Space => TangentSpace P p) :=
      ThinPartSourceMetricRegularity.source_analytic_bundle G.projection G.localDiffeo HG
        (LocalMaximalityCurveDensityTransport.sourceCover_surjective G.group G.projection
          G.quotient G.projection_eq)
    letI : IsContMDiffRiemannianBundle P 1 ThinPartFermi.Plane (fun p : Space => TangentSpace P p) :=
      IsContMDiffRiemannianBundle.of_le (n:=ω) (by simp)
    ∃ R : H0 →ₗ[ℝ] H0,
      (∀ u, ((sv (R u) : Lp ℝ 2 μN) : Space → ℝ) =ᵐ[μN]
        fun p => (sv u : Space → ℝ) (GlobalQuarter.homeomorph p)) ∧
      (∀ u v, D0n (R u) (R v) = D0n u v) ∧ (∀ u v, M0n (R u) (R v) = M0n u v) ∧
      Function.Surjective R := by
  letI : RiemannianBundle (fun p : Space => TangentSpace P p) := gR
  letI : IsContMDiffRiemannianBundle P ω ThinPartFermi.Plane (fun p : Space => TangentSpace P p) :=
    ThinPartSourceMetricRegularity.source_analytic_bundle G.projection G.localDiffeo HG
      (LocalMaximalityCurveDensityTransport.sourceCover_surjective G.group G.projection
        G.quotient G.projection_eq)
  letI : IsContMDiffRiemannianBundle P 1 ThinPartFermi.Plane (fun p : Space => TangentSpace P p) :=
    IsContMDiffRiemannianBundle.of_le (n:=ω) (by simp)
  have hφ : ContMDiff P P ∞ (GlobalQuarter.homeomorph : Space → Space) :=
    (realQuarter G).contMDiff.of_le le_top
  have hφs : ContMDiff P P ∞ (GlobalQuarter.homeomorph.symm : Space → Space) :=
    (realQuarter G).symm.contMDiff.of_le le_top
  have hiso : ∀ p (v w : TangentSpace P p),
      @inner ℝ (TangentSpace P (GlobalQuarter.homeomorph p)) _
        (mfderiv P P GlobalQuarter.homeomorph p v) (mfderiv P P GlobalQuarter.homeomorph p w) =
        @inner ℝ (TangentSpace P p) _ v w := fun p v w => metric G p v w
  have hisos : ∀ p (v w : TangentSpace P p),
      @inner ℝ (TangentSpace P (GlobalQuarter.homeomorph.symm p)) _
        (mfderiv P P GlobalQuarter.homeomorph.symm p v)
        (mfderiv P P GlobalQuarter.homeomorph.symm p w) =
        @inner ℝ (TangentSpace P p) _ v w := fun p v w =>
    T3NativeWPCover.metric G complexDiffeomorph.symm p v w
  have hmp : MeasurePreserving (GlobalQuarter.homeomorph : Space → Space) μN μN :=
    quarter_measurePreserving G
  have hmps : MeasurePreserving (GlobalQuarter.homeomorph.symm : Space → Space) μN μN :=
    ThinPartSourceSymmetry.measurePreserving G.group G.disjoint G.projection G.quotient
      G.projection_eq G.localDiffeo HG (realQuarter G).symm hisos
  have hφss : ContMDiff P P ∞ (GlobalQuarter.homeomorph.symm.symm : Space → Space) := by
    rw [Homeomorph.symm_symm]
    exact hφ
  refine ⟨LocalMaximalitySourceIsometryH1.action G.group G.disjoint G.projection G.quotient
      G.projection_eq G.localDiffeo HG A GlobalQuarter.homeomorph hφ hφs hmp hiso,
    ?_, ?_, ?_, ?_⟩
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

end Native

end Bolza.T3NativeQuarter

run_cmd do
  for n in [
    ``Bolza.T3NativeQuarter.coordinate_analytic,
    ``Bolza.T3NativeQuarter.chart_cover,
    ``Bolza.T3NativeQuarter.contMDiff,
    ``Bolza.T3NativeQuarter.symm_contMDiff,
    ``Bolza.T3NativeQuarter.complexDiffeomorph,
    ``Bolza.T3NativeQuarter.basis_quarter,
    ``Bolza.T3NativeQuarter.trial_quarter,
    ``Bolza.T3NativeQuarter.square_sum_quarter,
    ``Bolza.T3NativeQuarter.metric,
    ``Bolza.T3NativeQuarter.native_measurePreserving,
    ``Bolza.T3NativeQuarter.quarter_measurePreserving,
    ``Bolza.T3NativeQuarter.quarter_action] do
    let info ← Lean.getConstInfo n
    if info.type.hasSorry then Lean.throwError m!"{n}: recovery in TYPE"
    if let some value := info.value? then
      if value.hasSorry then Lean.throwError m!"{n}: recovery in VALUE"

#print axioms Bolza.T3NativeQuarter.coordinate_analytic
#print axioms Bolza.T3NativeQuarter.chart_cover
#print axioms Bolza.T3NativeQuarter.contMDiff
#print axioms Bolza.T3NativeQuarter.symm_contMDiff
#print axioms Bolza.T3NativeQuarter.complexDiffeomorph
#print axioms Bolza.T3NativeQuarter.basis_quarter
#print axioms Bolza.T3NativeQuarter.trial_quarter
#print axioms Bolza.T3NativeQuarter.square_sum_quarter
#print axioms Bolza.T3NativeQuarter.metric
#print axioms Bolza.T3NativeQuarter.native_measurePreserving
#print axioms Bolza.T3NativeQuarter.quarter_measurePreserving
#print axioms Bolza.T3NativeQuarter.quarter_action
