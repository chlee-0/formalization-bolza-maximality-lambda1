/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.GeneratorChange

/-! Beltrami actions of the actual generators on the actual selected source basis.

`GeneratorCellTransport.cell_law_at` uses the explicit unit factor
`c = FrameChange.phase (cell of g p → target chart) · pullPhase (deriv g.coordinate)`.
For the SAME c, the actual selected Beltrami basis `sourceSelected Cv G.rho n`
(`BeltramiEnergy.selected` of `QuadraticDifferential.beltrami n G.rho`) satisfies

  `sourceSelected n (g p) · conj c ^ 2 = g.sign n · sourceSelected (g.index n) p`.

Proof: `beltrami_compatible` moves the target value from the cell chart of `g p` to the
generator target chart (factor `conj (FrameChange.phase) ^ 2`), and `Generator.normalized`
with the derived `density_invariant` gives the chart-level law with `conj (pullPhase d) ^ 2`.

* `cell_beltrami_at`, `cell_beltrami`: the cell covector law of `cell_law_at` together with
  this Beltrami law for ONE phase.
* `raw_beltrami`: the exact `raw` covector law of `raw_law` with the same Beltrami law.
* `generator_beltrami_change`: the statement of `GeneratorChange.generator_change` plus
  `ch.beltrami (sourceSelected n) = g.sign n • sourceSelected (g.index n)` for the SAME
  `Change`, on `MeasurableFrame.canonicalCover`.
* `reciprocal_character`, `negation_character`: the half-turn forms
  `ch.beltrami (ν n) = charX n • ν n` and `ch.beltrami (ν n) = charZ n • ν n`.

The cycle law is `g.sign`/`g.index` form (`sign = (-1,1,-1)`, `index = (2,0,1)`).
Not in this file: the antipodal change, the frame laws of the H1 actions on a character frame, the
V₁/V₂ real bases, and the trial energy bound. No splitting identity, family, WP coverage
or radius follows. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace Bolza.GeneratorBeltramiAction
open Complex Topology Filter Bundle MeasureTheory
open scoped Manifold ContDiff ComplexConjugate ENNReal
open GluedCurve CurveAtlas GeneratorTransport GeneratorChartTransport QuadraticDifferential

local notation "Ic" => 𝓘(ℝ,ℂ)
local notation "P" => 𝓘(ℝ,ThinPartFermi.Plane)

/-- The patch value only depends on the point. -/
theorem beltrami_congr (n : Fin 3) (rho : ∀ i k, FrameRegularity.Patch i k → ℝ)
    (i : Bool) (k : Kind) (a b : FrameRegularity.Patch i k) (h : a.val = b.val) :
    beltrami n rho i k a = beltrami n rho i k b := by
  rw [Subtype.ext h]

attribute [local instance] T3AxialBaseline.sourcePseudoMetric
  T3AxialBaseline.sourceCharts T3AxialBaseline.sourceManifold

variable (G : WPNativeBolzaEvaluation.Geometry) (Cv : MeasurableFrame.Cover)

/-- The cell covector law and the Beltrami law with ONE explicit unit factor. -/
theorem cell_beltrami_at (g : Generator) (p : Space) :
    ∃ c : ℂ, normSq c = 1 ∧ (∀ (V W : ∀ q : Space, TangentSpace Ic q),
      mfderiv Ic Ic g.homeomorph p (W p) = V (g.homeomorph p) →
      LocalMaximalityCurveCoefficient.coefficient Cv G.rho W p =
        LocalMaximalityCurveCoefficient.coefficient Cv G.rho V (g.homeomorph p) * c) ∧
      ∀ n : Fin 3, sourceSelected Cv G.rho n (g.homeomorph p) * conj c ^ 2 =
        (g.sign n : ℂ) * sourceSelected Cv G.rho (g.index n) p := by
  obtain ⟨j1, h1⟩ := Cv.mem_cell p
  have hp : p ∈ (chart (Cv.side j1) (Cv.kind j1)).source := (Cv.cellLift j1 ⟨p, h1⟩).property
  have hwp : chart (Cv.side j1) (Cv.kind j1) p ∈ parameters (Cv.kind j1) := by
    have h := (chart (Cv.side j1) (Cv.kind j1)).map_source hp
    rwa [chart_target] at h
  obtain ⟨j', l, hw⟩ := g.cover (Cv.side j1) (Cv.kind j1) _ hwp
  obtain ⟨j2, h2⟩ := Cv.mem_cell (g.homeomorph p)
  have hq2 : g.homeomorph p ∈ (chart (Cv.side j2) (Cv.kind j2)).source :=
    (Cv.cellLift j2 ⟨g.homeomorph p, h2⟩).property
  have hgp : g.homeomorph p ∈ (chart (g.targetSide (Cv.side j1) j') l).source := by
    have h := image_mem g (Cv.side j1) j' (Cv.kind j1) l _ hw
    rwa [(chart (Cv.side j1) (Cv.kind j1)).left_inv hp] at h
  refine ⟨FrameChange.phase (Cv.side j2) (g.targetSide (Cv.side j1) j') (Cv.kind j2) l
      (g.homeomorph p) *
      pullPhase (deriv (g.coordinate (Cv.side j1) j' (Cv.kind j1) l)
        (chart (Cv.side j1) (Cv.kind j1) p)), ?_, ?_, ?_⟩
  · exact GeneratorCellTransport.unit_mul _ _ (FrameChange.phase_unit _ _ _ _ _ hq2 hgp)
      (GeneratorChartTransport.phase_unit g _ _ _ _ _ hw)
  · intro V W hW
    rw [LocalMaximalityCurveCoefficient.coefficient_of_mem Cv G.rho W h1,
      LocalMaximalityCurveCoefficient.coefficient_of_mem Cv G.rho V h2]
    have H := GeneratorDensityInvariant.coefficient_law_actual G g (Cv.side j1) j' (Cv.kind j1) l
      (chart (Cv.side j1) (Cv.kind j1) p) hw
      (W ((chart (Cv.side j1) (Cv.kind j1)).symm (chart (Cv.side j1) (Cv.kind j1) p)))
    have gen : ∀ q : Space, q = p →
        ∀ (hq : q ∈ (chart (Cv.side j1) (Cv.kind j1)).source)
          (hgq : g.homeomorph q ∈ (chart (g.targetSide (Cv.side j1) j') l).source),
        LocalMaximalityCurveCoefficient.localCoefficient G.rho (Cv.side j1) (Cv.kind j1) q hq (W q) =
          LocalMaximalityCurveCoefficient.localCoefficient G.rho (g.targetSide (Cv.side j1) j') l
              (g.homeomorph q) hgq (mfderiv Ic Ic g.homeomorph q (W q)) *
            pullPhase (deriv (g.coordinate (Cv.side j1) j' (Cv.kind j1) l)
              (chart (Cv.side j1) (Cv.kind j1) p)) →
        LocalMaximalityCurveCoefficient.localCoefficient G.rho (Cv.side j1) (Cv.kind j1) p hp (W p) =
          LocalMaximalityCurveCoefficient.localCoefficient G.rho (g.targetSide (Cv.side j1) j') l
              (g.homeomorph p) hgp (mfderiv Ic Ic g.homeomorph p (W p)) *
            pullPhase (deriv (g.coordinate (Cv.side j1) j' (Cv.kind j1) l)
              (chart (Cv.side j1) (Cv.kind j1) p)) := by
      rintro q rfl hq hgq h
      exact h
    have H' := gen _ ((chart (Cv.side j1) (Cv.kind j1)).left_inv hp) _ _ H
    rw [hW] at H'
    rw [H', GeneratorCellTransport.local_change G.rho G.compatible G.positive (Cv.side j2)
      (g.targetSide (Cv.side j1) j') (Cv.kind j2) l (g.homeomorph p) hq2 hgp (V (g.homeomorph p))]
    ring
  · intro n
    have ht := (g.source_target (Cv.side j1) j' (Cv.kind j1) l _ hw).2.1
    have hN := g.normalized G.rho G.positive n (Cv.side j1) j' (Cv.kind j1) l
      (chart (Cv.side j1) (Cv.kind j1) p) hw hwp ht
      (GeneratorDensityInvariant.density_invariant G g (Cv.side j1) j' (Cv.kind j1) l _ hw)
    rw [parameterMu_eq_beltrami, parameterMu_eq_beltrami] at hN
    have hTv : (QuadraticGram.parameterPoint (g.targetSide (Cv.side j1) j') l
        (g.coordinate (Cv.side j1) j' (Cv.kind j1) l (chart (Cv.side j1) (Cv.kind j1) p))
          ht).val = g.homeomorph p :=
      ((g.source_target (Cv.side j1) j' (Cv.kind j1) l _ hw).2.2).trans
        (congrArg g.homeomorph ((chart (Cv.side j1) (Cv.kind j1)).left_inv hp))
    have hSv : (QuadraticGram.parameterPoint (Cv.side j1) (Cv.kind j1)
        (chart (Cv.side j1) (Cv.kind j1) p) hwp).val = p :=
      (chart (Cv.side j1) (Cv.kind j1)).left_inv hp
    have hcompat := beltrami_compatible n G.rho G.compatible G.positive (Cv.side j2)
      (g.targetSide (Cv.side j1) j') (Cv.kind j2) l (g.homeomorph p) hq2 hgp
    have e1 : beltrami n G.rho (Cv.side j2) (Cv.kind j2) (Cv.cellLift j2 ⟨g.homeomorph p, h2⟩) =
        beltrami n G.rho (Cv.side j2) (Cv.kind j2) ⟨g.homeomorph p, hq2⟩ :=
      beltrami_congr _ _ _ _ _ _ rfl
    have e2 : beltrami n G.rho (g.targetSide (Cv.side j1) j') l ⟨g.homeomorph p, hgp⟩ =
        beltrami n G.rho (g.targetSide (Cv.side j1) j') l
          (QuadraticGram.parameterPoint (g.targetSide (Cv.side j1) j') l
            (g.coordinate (Cv.side j1) j' (Cv.kind j1) l (chart (Cv.side j1) (Cv.kind j1) p)) ht) :=
      beltrami_congr _ _ _ _ _ _ hTv.symm
    have e3 : beltrami (g.index n) G.rho (Cv.side j1) (Cv.kind j1) (Cv.cellLift j1 ⟨p, h1⟩) =
        beltrami (g.index n) G.rho (Cv.side j1) (Cv.kind j1)
          (QuadraticGram.parameterPoint (Cv.side j1) (Cv.kind j1)
            (chart (Cv.side j1) (Cv.kind j1) p) hwp) :=
      beltrami_congr _ _ _ _ _ _ hSv.symm
    rw [sourceSelected, sourceSelected, BeltramiEnergy.selected_of_mem Cv _ h2,
      BeltramiEnergy.selected_of_mem Cv _ h1, e1, e3, ← hN, ← e2, hcompat]
    simp only [map_mul]
    ring

/-- ONE unit phase function with the cell covector law and the Beltrami law. -/
theorem cell_beltrami (g : Generator) :
    ∃ phase : Space → ℂ, (∀ p, normSq (phase p) = 1) ∧
      (∀ (V W : ∀ q : Space, TangentSpace Ic q) (p : Space),
        mfderiv Ic Ic g.homeomorph p (W p) = V (g.homeomorph p) →
        LocalMaximalityCurveCoefficient.coefficient Cv G.rho W p =
          LocalMaximalityCurveCoefficient.coefficient Cv G.rho V (g.homeomorph p) * phase p) ∧
      ∀ (n : Fin 3) (p : Space), sourceSelected Cv G.rho n (g.homeomorph p) * conj (phase p) ^ 2 =
        (g.sign n : ℂ) * sourceSelected Cv G.rho (g.index n) p := by
  choose c hc1 hc2 hc3 using fun p => cell_beltrami_at G Cv g p
  exact ⟨c, hc1, fun V W p h => hc2 p V W h, fun n p => hc3 p n⟩

/-- The exact `raw` covector law and the Beltrami law for ONE unit phase function. -/
theorem raw_beltrami (g : Generator) :
    letI : RiemannianBundle (fun p : Space => TangentSpace P p) :=
      LocalMaximalityModelMetric.bundle (gC := G.metric)
    ∃ c : Space → ℂ, (∀ p, normSq (c p) = 1) ∧
      (∀ (V : Space → ThinPartFermi.Plane) (p : Space),
        LocalMaximalityCurveH1Coefficient.raw Cv G.rho
            (LocalMaximalitySourceIsometryH1.tfield g.homeomorph V) p =
          LocalMaximalityCurveH1Coefficient.raw Cv G.rho V (g.homeomorph p) * c p) ∧
      ∀ (n : Fin 3) (p : Space), sourceSelected Cv G.rho n (g.homeomorph p) * conj (c p) ^ 2 =
        (g.sign n : ℂ) * sourceSelected Cv G.rho (g.index n) p := by
  letI : RiemannianBundle (fun p : Space => TangentSpace P p) :=
    LocalMaximalityModelMetric.bundle (gC := G.metric)
  obtain ⟨c, hc1, hc2, hc3⟩ := cell_beltrami G Cv g
  refine ⟨c, hc1, fun V p => ?_, hc3⟩
  change LocalMaximalityCurveCoefficient.coefficient Cv G.rho
      (fun q => LocalMaximalityModelMetric.tangentEquiv q
        (LocalMaximalitySourceIsometryH1.tfield g.homeomorph V q)) p =
    LocalMaximalityCurveCoefficient.coefficient Cv G.rho
      (fun q => LocalMaximalityModelMetric.tangentEquiv q (V q)) (g.homeomorph p) * c p
  apply hc2
  have hb := GeneratorDensityInvariant.bridge g.homeomorph p
    (GeneratorDensityInvariant.generator_mdiff_all g p)
    (GeneratorDensityInvariant.generator_real_mdiff G g p)
    (LocalMaximalitySourceIsometryH1.tfield g.homeomorph V p)
  rw [← hb]
  congr 1
  exact GeneratorRawTransport.real_fwd G g p (V (g.homeomorph p))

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
local notation "NU" => sourceSelected MeasurableFrame.canonicalCover G.rho

/-- `generator_change` plus the Beltrami action on the actual selected basis, for the
SAME `Change`. -/
theorem generator_beltrami_change (k : Generator) :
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
      (∀ D : H0 →ₗ[ℝ] (Space → ℂ), (∀ u, D u =ᵐ[mu0] RAW (GRAD u)) →
        ∀ u, D (R u) =ᵐ[mu0] ch.covector (D u)) ∧
      ∀ n : Fin 3, ch.beltrami (NU n) = (k.sign n : ℂ) • NU (k.index n) := by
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
  obtain ⟨c, hc1, hc2, hc3⟩ := raw_beltrami G MeasurableFrame.canonicalCover k
  let ch : FormPullback.Change mu0 :=
    { map := k.homeomorph.toMeasurableEquiv
      preserving := hmp
      phase := c
      unit := Filter.Eventually.of_forall hc1
      anti := false }
  refine ⟨LocalMaximalitySourceIsometryH1.action G.group G.disjoint G.projection G.quotient
      G.projection_eq G.localDiffeo HG A k.homeomorph hφ hφs hmp hiso, ch,
    ?_, ?_, ?_, fun x => rfl, rfl, ?_, ?_⟩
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
  · intro n
    funext x
    change NU n (k.homeomorph x) * conj (c x) ^ 2 = (k.sign n : ℂ) * NU (k.index n) x
    exact hc3 n x

/-- The half turn `reciprocal` acts on the actual selected basis by `charX`. -/
theorem reciprocal_character :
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
      (∀ u v, D0n (R u) (R v) = D0n u v) ∧ (∀ u v, M0n (R u) (R v) = M0n u v) ∧
      (∀ x, ch.map x = Generator.reciprocal.homeomorph x) ∧ ch.anti = false ∧
      (∀ D : H0 →ₗ[ℝ] (Space → ℂ), (∀ u, D u =ᵐ[mu0] RAW (GRAD u)) →
        ∀ u, D (R u) =ᵐ[mu0] ch.covector (D u)) ∧
      ∀ n : Fin 3, ch.beltrami (NU n) = (Octahedral.charX n : ℂ) • NU n := by
  obtain ⟨R, ch, -, hD0, hM0, hmap, hanti, hlaw, hB⟩ :=
    generator_beltrami_change G A Generator.reciprocal
  exact ⟨R, ch, hD0, hM0, hmap, hanti, hlaw, fun n => hB n⟩

/-- The half turn `negation` acts on the actual selected basis by `charZ`. -/
theorem negation_character :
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
      (∀ u v, D0n (R u) (R v) = D0n u v) ∧ (∀ u v, M0n (R u) (R v) = M0n u v) ∧
      (∀ x, ch.map x = Generator.negation.homeomorph x) ∧ ch.anti = false ∧
      (∀ D : H0 →ₗ[ℝ] (Space → ℂ), (∀ u, D u =ᵐ[mu0] RAW (GRAD u)) →
        ∀ u, D (R u) =ᵐ[mu0] ch.covector (D u)) ∧
      ∀ n : Fin 3, ch.beltrami (NU n) = (Octahedral.charZ n : ℂ) • NU n := by
  obtain ⟨R, ch, -, hD0, hM0, hmap, hanti, hlaw, hB⟩ :=
    generator_beltrami_change G A Generator.negation
  exact ⟨R, ch, hD0, hM0, hmap, hanti, hlaw, fun n => hB n⟩

end Bolza.GeneratorBeltramiAction

run_cmd do
  for n in [``Bolza.GeneratorBeltramiAction.beltrami_congr,
      ``Bolza.GeneratorBeltramiAction.cell_beltrami_at,
      ``Bolza.GeneratorBeltramiAction.cell_beltrami,
      ``Bolza.GeneratorBeltramiAction.raw_beltrami,
      ``Bolza.GeneratorBeltramiAction.generator_beltrami_change,
      ``Bolza.GeneratorBeltramiAction.reciprocal_character,
      ``Bolza.GeneratorBeltramiAction.negation_character] do
    let info ← Lean.getConstInfo n
    if info.type.hasSorry then Lean.throwError m!"{n}: recovery in TYPE"
    if let some value := info.value? then
      if value.hasSorry then Lean.throwError m!"{n}: recovery in VALUE"

#print axioms Bolza.GeneratorBeltramiAction.beltrami_congr
#print axioms Bolza.GeneratorBeltramiAction.cell_beltrami_at
#print axioms Bolza.GeneratorBeltramiAction.cell_beltrami
#print axioms Bolza.GeneratorBeltramiAction.raw_beltrami
#print axioms Bolza.GeneratorBeltramiAction.generator_beltrami_change
#print axioms Bolza.GeneratorBeltramiAction.reciprocal_character
#print axioms Bolza.GeneratorBeltramiAction.negation_character
