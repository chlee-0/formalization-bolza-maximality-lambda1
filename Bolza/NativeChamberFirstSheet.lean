/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.NativeChamberSheetBudgets
public import Bolza.NativeChamberRatio
public import Bolza.VectorTrial

/-! The x-sheet over the record chamber on the FIRST affine copy, and the open-chamber budgets
of `hch`.

`NativeChamberSheetChart.sheetInclusion = inclusion true` is
the SECOND affine copy. There `branch = 1/x` (`BranchProjection.branch_second`) and
`crd = (-Z, X, -Y)` of the sheet coordinate (`VectorTrial.coordinates_restriction true`). So
`NativeChamberSheetBudgets.pi ⁻¹' T` is the chamber `{0 < -c₂ < c₁ < -c₀}`, not the record
chamber. The accepted S1–S4 theorems stay correct as stated; only their identification with the
record chamber was wrong. This module repeats S1–S4 on `inclusion false`, where `branch = x`
(`BranchProjection.branch_first`).

* S1' `first_sheet_chart_maximal`: the x-sheet of `firstInclusion = inclusion false` is in the
  maximal complex atlas (same proof as S1: `CurveAtlas` graph charts of the first copy).
* S2' `piF`, `piF_sheet`, `piF_range`.
* S3' `first_flip`: the actual hyperelliptic involution acts on the first copy as `(x,y) ↦ (x,-y)`.
* `first_sheet_budgets`: `branch_sheet_budgets` on the SAME G with these data.
* `first_sheet_signed_integral`: an integrable signed density with equal values on the
  two sheets has chamber integral twice the weighted planar integral.
* S5a `domain_chamber`, `first_coordinates`, `preimage_chamber`:
  `piF ⁻¹' T = sourceChamber crd = crd⁻¹ {0 < Y < X < Z}`, the record chamber.
* S5b `coefficient_energy_density` (generic) and `energy_density_eq`: pointwise, the smooth metric gradient density of the trial components
  is the literal coefficient density `∑ₙ 4‖coefₙ‖²` of `hch`.
* S5c `open_chamber_budgets`: with `νN = μN` (`T3NativeWPMeasure.native_volume`), there is an
  actual branch H with

      ∫_{crd⁻¹ openChamber} ∑ₙ componentₙ² dνN = 2 ∑ₙ ∫_T coefficient H · (componentₙ ∘ sheet⁻¹)²,
      ∫_{crd⁻¹ openChamber} ∑ₙ 4‖coefₙ‖² dνN = 2 ∑ₙ ∫_T |∇(componentₙ ∘ sheet⁻¹)|².

Not proved here (S5d): the closed-chamber walls on the energy side of `hch`, duty D1 (that
`coefficient H` is the record weight `ρ²`), D2 and any numerical value. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
namespace Bolza.NativeChamberFirstSheetGeneric
open Topology Set Filter MeasureTheory Bundle
open scoped ContDiff Manifold UpperHalfPlane ENNReal InnerProductSpace
open GluedCurve ThinPartFermi ThinPartEmbeddedCollar ThinPartAmbientCharts
local notation "C" => 𝓘(ℝ,ℂ)
local notation "P" => 𝓘(ℝ,Plane)
local notation "IR" => 𝓘(ℝ,ℝ)
variable [g0 : RiemannianBundle (fun p : Space => TangentSpace C p)]
  (cover : MeasurableFrame.Cover) (rho : ∀ i k,FrameRegularity.Patch i k → ℝ)
  (hr : FrameChange.Compatible rho)
  (hbase : ∀ p (v w : TangentSpace C p),g0.g.inner p v w=
    FrameChange.assembledMetric cover rho p v w)
  (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ) (pr : ℍ → Space)
  (e : Ambient Γ ≃ₜ Space) (ep : ∀ z,e (ambientProjection Γ z)=pr z)
  (sm : letI := ThinPartRealModel.chartedSpace Space
    IsLocalDiffeomorph C P ω pr)
  (hg : letI := ThinPartRealModel.chartedSpace Space
    letI := LocalMaximalityModelMetric.bundle (gC := g0)
    ∀ (z : ℍ) (v w : TangentSpace C z),
      inner ℝ (mfderiv C P pr z v) (mfderiv C P pr z w)=
      upperMetric z (ThinPartFermiCovering.realTangent z v)
        (ThinPartFermiCovering.realTangent z w))
include hr hbase ep sm hg

/-- The literal smooth metric gradient density of a finite smooth family with assembled frame
data is, pointwise, the literal coefficient density `∑ᵢ 4‖coefficientᵢ‖²`. -/
theorem coefficient_energy_density {Z : Type} [AddCommGroup Z] [Module ℝ Z]
    (T : Z →ₗ[ℝ] (Space → ℝ)) (hT : ∀ z,ContMDiff C IR ω (T z)) {ι : Type*} [Fintype ι]
    (z : ι → Z) (y : Space) :
    letI := LocalMaximalityCurveModelVolume.baseMetric
    letI := ThinPartRealModel.chartedSpace Space
    letI : IsManifold P ω Space := ThinPartRealModel.analytic_manifold
    letI := LocalMaximalityModelMetric.bundle (gC := g0)
    ThinPartChamberBudgets.energyDensity Γ h e (fun i => T (z i)) y =
      ∑ i, 4 * ‖SmoothFrame.coefficient T hT cover rho (z i) y‖ ^ 2 := by
  letI := LocalMaximalityCurveModelVolume.baseMetric
  letI := ThinPartRealModel.chartedSpace Space
  letI : IsManifold P ω Space := ThinPartRealModel.analytic_manifold
  letI := LocalMaximalityModelMetric.bundle (gC := g0)
  unfold ThinPartChamberBudgets.energyDensity
  refine Finset.sum_congr rfl (fun i _ => ?_)
  have hInf : ContMDiff C IR ∞ (T (z i)) := (hT (z i)).of_le (by simp)
  let X0 := fun p => SmoothEnergy.gradient T cover rho (z i) p
  have hpos := LocalMaximalityCurveCoefficient.rho_pos cover rho hr hbase
  have hX : ∀ p v,g0.g.inner p (X0 p) v=mfderiv C IR (T (z i)) p v := by
    intro p v
    rw [hbase]
    exact SmoothEnergy.gradient_pairing T cover rho hr hpos (z i) p v
  have hReal := LocalMaximalityModelSourceTrial.gradient_eq (gC := g0)
    Γ h pr e ep sm hg (T (z i)) hInf X0 hX
  rw [hReal, ← real_inner_self_eq_norm_sq]
  exact (LocalMaximalityModelMetric.gradient_energy (gC := g0) y (X0 y) (X0 y)).trans (by
    rw [hbase]
    exact SmoothEnergy.energyDensity_eq T hT cover rho hr hpos (z i) y)

end Bolza.NativeChamberFirstSheetGeneric

namespace Bolza.NativeChamberFirstSheet
open Set Topology Filter MeasureTheory Bundle
open scoped ContDiff Manifold UpperHalfPlane ENNReal InnerProductSpace
open GluedCurve CurveAtlas NativeChamberSheetChart ThinPartUniformizingCoefficient

local notation "CC" => 𝓘(ℂ,ℂ)
local notation "C" => 𝓘(ℝ,ℂ)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "P" => 𝓘(ℝ,ThinPartFermi.Plane)
local notation "D" => ThinPartChamberTopology.domain
local notation "T" => ThinPartRealModel.coordinates '' D
local notation "crd" => SphereGeneratorAction.coordinates

/-- The first affine copy of the actual glued curve (`branch = x` there). -/
def firstInclusion : ThinPartChamberSheets.Affine → Space :=
  fun p => inclusion false (toCurve p)

theorem firstInclusion_openEmbedding : IsOpenEmbedding firstInclusion :=
  (inclusion_openEmbedding false).comp affineHomeomorph.isOpenEmbedding

theorem first_sheet_apply (p : ThinPartChamberSheets.Affine) :
    ThinPartHolomorphicSheets.complexCharts firstInclusion firstInclusion_openEmbedding 0
      (firstInclusion p) = p.val.1 := by
  change ((ThinPartChamberSheets.chart ((0 : Fin 2) == 1)).lift_openEmbedding
    firstInclusion_openEmbedding) (firstInclusion p) = _
  rw [OpenPartialHomeomorph.lift_openEmbedding_apply]
  rfl

theorem first_sheet_symm (z : ℂ) :
    (ThinPartHolomorphicSheets.complexCharts firstInclusion firstInclusion_openEmbedding 0).symm z =
      firstInclusion (ThinPartChamberSheets.parameter false z) := rfl

/-- S1': the x-sheet over the chamber on the first copy is an actual complex chart. -/
theorem first_sheet_chart_maximal :
    ThinPartHolomorphicSheets.complexCharts firstInclusion firstInclusion_openEmbedding 0 ∈
      IsManifold.maximalAtlas CC ω Space := by
  rw [IsManifold.mem_maximalAtlas_iff_contMDiffOn]
  constructor
  · intro y hy
    have hy' : y ∈ firstInclusion '' (ThinPartChamberSheets.chart false).source := hy
    obtain ⟨p, hp, rfl⟩ := hy'
    have hp' : p ∈ ThinPartChamberSheets.source false := hp
    have hy0 : (toCurve p).val.2 ≠ 0 := by
      change p.val.2 ≠ 0
      rw [ThinPartChamberSheets.sheet_identity false p hp']
      exact ThinPartChamberSheets.value_nonzero false _
    let k : Kind := .graph (toCurve p) hy0
    have hye : firstInclusion p ∈ (chart false k).source := by
      rw [chart_source]
      exact ⟨toCurve p, (UnbranchedChart.center_mem _ _ (toCurve p).property hy0).2, rfl⟩
    have heq : (ThinPartHolomorphicSheets.complexCharts firstInclusion
        firstInclusion_openEmbedding 0 : Space → ℂ) =ᶠ[𝓝 (firstInclusion p)] chart false k := by
      filter_upwards [(chart false k).open_source.mem_nhds hye] with y' hy'
      rw [chart_source] at hy'
      obtain ⟨r, hr, rfl⟩ := hy'
      have h1 := first_sheet_apply (ofCurve r)
      have h2 : r.val.1 = chart false k (inclusion false r) := by
        rw [chart_apply]
        exact (affine_at k ⟨r, hr⟩).symm
      exact h1.trans h2
    exact ((contMDiffAt_of_mem_maximalAtlas
      (IsManifold.subset_maximalAtlas (chart_mem false k)) hye).congr_of_eventuallyEq
        heq).contMDiffWithinAt
  · intro z hz
    have hzD : z ∈ D := hz
    have hpv := ThinPartChamberSheets.parameter_val false z hzD
    let q : GluedCurve.Affine := toCurve (ThinPartChamberSheets.parameter false z)
    have hq1 : q.val.1 = z := by
      change (ThinPartChamberSheets.parameter false z).val.1 = z
      rw [hpv]
    have hq2v : q.val.2 = ThinPartChamberSheets.value false z := by
      change (ThinPartChamberSheets.parameter false z).val.2 = _
      rw [hpv]
    have hq2 : q.val.2 ≠ 0 := by
      rw [hq2v]
      exact ThinPartChamberSheets.value_nonzero false z
    let k : Kind := .graph q hq2
    have hzb : z ∈ UnbranchedChart.baseDomain q.val.2 := by
      have h := UnbranchedChart.center_in_domain q.val.1 q.val.2 q.property hq2
      rwa [hq1] at h
    have hze : z ∈ (chart false k).target := by
      rw [chart_target]
      exact hzb
    have hcen : UnbranchedChart.unitRoot q.val.2 z = 1 := by
      have h := UnbranchedChart.unitRoot_center q.val.1 q.val.2 q.property hq2
      rwa [hq1] at h
    have hcont : ContinuousAt (fun w => ThinPartChamberSheets.value false w +
        q.val.2 * UnbranchedChart.unitRoot q.val.2 w) z :=
      (ThinPartChamberSheets.value_analytic false z hzD).continuousAt.add
        (continuousAt_const.mul (UnbranchedChart.analytic_unitRoot _ z hzb).continuousAt)
    have hne : ThinPartChamberSheets.value false z +
        q.val.2 * UnbranchedChart.unitRoot q.val.2 z ≠ 0 := by
      rw [hcen, mul_one, hq2v, ← two_mul]
      exact mul_ne_zero two_ne_zero (ThinPartChamberSheets.value_nonzero false z)
    have heq : (ThinPartHolomorphicSheets.complexCharts firstInclusion
        firstInclusion_openEmbedding 0).symm =ᶠ[𝓝 z] (chart false k).symm := by
      filter_upwards [ThinPartChamberTopology.domain_open.mem_nhds hzD,
        (UnbranchedChart.base_open _).mem_nhds hzb,
        hcont.eventually (isOpen_compl_singleton.mem_nhds hne)] with w hwD hwb hwne
      rw [first_sheet_symm, chart_inverse false k w hwb]
      change inclusion false (toCurve (ThinPartChamberSheets.parameter false w)) = _
      congr 1
      apply Subtype.ext
      change (ThinPartChamberSheets.parameter false w).val =
        UnbranchedChart.parametrization q.val.2 w
      rw [ThinPartChamberSheets.parameter_val false w hwD]
      exact (UnbranchedChart.parameter_coordinate q.val.2 hq2
        (w, ThinPartChamberSheets.value false w)
        ⟨ThinPartChamberSheets.value_square false w hwD, hwb, hwne⟩).symm
    exact ((contMDiffAt_symm_of_mem_maximalAtlas
      (IsManifold.subset_maximalAtlas (chart_mem false k)) hze).congr_of_eventuallyEq
        heq).contMDiffWithinAt

/-- S2': the x-coordinate of the first affine copy; elsewhere a value outside the chamber. -/
def piF (y : Space) : ThinPartFermi.Plane := by
  classical
  exact if h : ∃ p : ThinPartChamberSheets.Affine, firstInclusion p = y then
    ThinPartRealModel.coordinates (Classical.choose h).val.1
  else ThinPartRealModel.coordinates 0

theorem piF_sheet (p : ThinPartChamberSheets.Affine) :
    piF (firstInclusion p) = ThinPartRealModel.coordinates p.val.1 := by
  have hex : ∃ q : ThinPartChamberSheets.Affine, firstInclusion q = firstInclusion p := ⟨p, rfl⟩
  unfold piF
  rw [dif_pos hex, firstInclusion_openEmbedding.injective (Classical.choose_spec hex)]

theorem piF_range : piF ⁻¹' T ⊆ range firstInclusion := by
  intro y hy
  by_contra hn
  have hn' : ¬ ∃ p : ThinPartChamberSheets.Affine, firstInclusion p = y := hn
  have hval : piF y = ThinPartRealModel.coordinates 0 := by
    unfold piF
    rw [dif_neg hn']
  have hy' : piF y ∈ T := hy
  rw [hval] at hy'
  obtain ⟨z, hz, hze⟩ := hy'
  have hz0 : z = 0 := ThinPartRealModel.coordinates.injective hze
  rw [hz0] at hz
  simp [ThinPartChamberTopology.domain] at hz

/-- S3': the actual hyperelliptic involution flips the first copy. -/
theorem first_flip (p : ThinPartChamberSheets.Affine) :
    NativeChamberSheetBudgets.hyperellipticDiffeo (firstInclusion p) =
      firstInclusion (ThinPartPromotedSheets.flip p) := by
  rw [NativeChamberSheetBudgets.hyperellipticDiffeo_apply]
  change GlobalReciprocal.hyperelliptic (inclusion false (toCurve p)) = _
  rw [GlobalReciprocal.square_restriction]
  rfl

/-- S5a: the record chamber in the branch coordinate x. -/
theorem domain_chamber (x : ℂ) :
    x ∈ D ↔ (![BranchTrial.sphereZ x, BranchTrial.sphereX x, BranchTrial.sphereY x] :
      Fin 3 → ℝ) ∈ ThinPartCoordinateChambers.chamber := by
  rw [ThinPartCoordinateChambers.chamber_iff]
  have hd : 0 < 1 + Complex.normSq x := by
    have := Complex.normSq_nonneg x
    linarith
  change (0 < x.im ∧ x.im < x.re ∧ Complex.normSq x + 2 * x.re < 1) ↔
    (0 < 2 * x.im / (1 + Complex.normSq x) ∧
      2 * x.im / (1 + Complex.normSq x) < 2 * x.re / (1 + Complex.normSq x) ∧
      2 * x.re / (1 + Complex.normSq x) < (1 - Complex.normSq x) / (1 + Complex.normSq x))
  simp only [div_pos_iff_of_pos_right hd, div_lt_div_iff_of_pos_right hd]
  constructor <;> rintro ⟨h1, h2, h3⟩ <;> constructor
  · linarith
  · constructor <;> linarith
  · linarith
  · constructor <;> linarith

theorem first_coordinates (a : GluedCurve.Affine) :
    crd (inclusion false a) =
      ![BranchTrial.sphereZ a.val.1, BranchTrial.sphereX a.val.1, BranchTrial.sphereY a.val.1] := by
  rw [VectorTrial.coordinates_restriction]
  rfl

theorem infinity_not_chamber : crd GluedCurve.infinity ∉ ThinPartCoordinateChambers.chamber := by
  intro h
  rw [ThinPartCoordinateChambers.chamber_iff] at h
  have h2 : crd GluedCurve.infinity 2 = 0 := by
    unfold SphereGeneratorAction.coordinates
    simp [SphereMarking.surface_infinity, SphereMarking.axis]
  rw [h2] at h
  exact lt_irrefl 0 h.1

/-- S5a: the first-copy sheet region is exactly the record chamber `{0 < Y < X < Z}`. -/
theorem preimage_chamber :
    piF ⁻¹' T = ThinPartCoordinateChambers.sourceChamber crd := by
  ext y
  constructor
  · intro hy
    obtain ⟨p, rfl⟩ := piF_range hy
    have hy' : piF (firstInclusion p) ∈ T := hy
    rw [piF_sheet, ThinPartRealModel.coordinates.injective.mem_set_image] at hy'
    change crd (inclusion false (toCurve p)) ∈ ThinPartCoordinateChambers.chamber
    rw [first_coordinates]
    exact (domain_chamber _).1 hy'
  · intro hy
    change crd y ∈ ThinPartCoordinateChambers.chamber at hy
    rcases GluedCurve.point_cases y with ⟨a, rfl⟩ | rfl
    · rw [first_coordinates] at hy
      have hp := piF_sheet (ofCurve a)
      change piF (inclusion false a) = ThinPartRealModel.coordinates a.val.1 at hp
      change piF (inclusion false a) ∈ T
      rw [hp]
      exact mem_image_of_mem _ ((domain_chamber _).2 hy)
    · exact (infinity_not_chamber hy).elim

variable (G : WPNativeBolzaEvaluation.Geometry)
local notation "gR" => LocalMaximalityModelMetric.bundle (gC:=G.metric)
local notation "HG" => LocalMaximalityCurveDensityRegularity.cover_isometry
  G.metric G.projection G.localDiffeo G.pullback
local notation "μN" => ThinPartSourceVolume.metricVolume G.group G.disjoint G.quotient
local notation "νN" => LocalMaximalityCurveModelVolume.realAtlasVolume G.metric
local notation "fsheet" => ThinPartPromotedSheets.charts firstInclusion firstInclusion_openEmbedding 0
attribute [local instance] T3AxialBaseline.sourcePseudoMetric
  T3AxialBaseline.sourceCharts T3AxialBaseline.sourceManifold

/-- A signed integrable chamber density that agrees on the two sheets
has native chamber integral twice the signed planar integral. -/
theorem first_sheet_signed_integral (f : Space → ℝ) :
    letI : RiemannianBundle (fun p : Space => TangentSpace P p) := gR
    Integrable f μN →
    (∀ p ∈ T, f (NativeChamberSheetBudgets.hyperellipticDiffeo ((fsheet).symm p)) =
      f ((fsheet).symm p)) →
    ∃ H : ℂ → ℍ, Set.InjOn H D ∧ (∀ z ∈ D, ContMDiffAt CC CC ω H z) ∧
      (∀ p ∈ T, G.projection (planeLift H p) = (fsheet).symm p) ∧
      (∫ y in ThinPartCoordinateChambers.sourceChamber crd, f y ∂μN) =
        2 * ∫ p in T, coefficient H p * f ((fsheet).symm p) := by
  letI : RiemannianBundle (fun p : Space => TangentSpace P p) := gR
  letI := ThinPartSourceMetricRegularity.source_analytic_bundle G.projection G.localDiffeo HG
    (ThinPartCurvatureIntegral.source_surjective G.group G.projection G.quotient G.projection_eq)
  letI : IsContMDiffRiemannianBundle P 1 ThinPartFermi.Plane
      (fun y : Space => TangentSpace P y) :=
    IsContMDiffRiemannianBundle.of_le (show (1 : ℕ∞ω) ≤ ω by simp)
  intro hf hEven
  let cs := T3NativeWPCover.complex_localDiffeo G
  let cov := ThinPartHolomorphicSheets.source_covering G.group G.disjoint G.projection
    G.quotient G.projection_eq
  let surj := ThinPartCurvatureIntegral.source_surjective G.group G.projection G.quotient
    G.projection_eq
  let F := NativeChamberSheetBudgets.hyperellipticDiffeo
  let swap := ThinPartHolomorphicSource.realDiffeomorph G.projection cov surj cs G.localDiffeo F
  let sheetCharts := ThinPartPromotedSheets.charts firstInclusion firstInclusion_openEmbedding
  have ht (j : Fin 2) : (sheetCharts j).target = T :=
    ThinPartPromotedSheets.charts_target firstInclusion firstInclusion_openEmbedding j
  have hc0 : sheetCharts 0 ∈ IsManifold.maximalAtlas P ω Space :=
    ThinPartCoverAtlasCompatibility.promoted_maximal G.projection cs G.localDiffeo surj
      firstInclusion firstInclusion_openEmbedding 0 first_sheet_chart_maximal
  obtain ⟨H, hInj, hAnalytic, hDiff, hLift⟩ :=
    ThinPartHolomorphicSheets.exists_reference_branch G.group G.disjoint G.projection
      G.quotient G.projection_eq cs firstInclusion firstInclusion_openEmbedding
      first_sheet_chart_maximal
  let B : Fin 2 → Diffeomorph P P Space Space ω := fun j =>
    if j = 1 then swap else Diffeomorph.refl P Space ω
  have hB (j : Fin 2) (y : Space) (u v : TangentSpace P y) :
      inner ℝ (mfderiv P P (B j) y u) (mfderiv P P (B j) y v) = inner ℝ u v := by
    fin_cases j
    · change inner ℝ (mfderiv P P (id : Space → Space) y u)
          (mfderiv P P (id : Space → Space) y v) = _
      rw [mfderiv_id] <;> rfl
    · exact ThinPartHolomorphicSource.metric G.projection cov surj cs G.localDiffeo F HG y u v
  have hMove (j : Fin 2) (p : ThinPartFermi.Plane) (hp : p ∈ T) :
      B j ((sheetCharts 0).symm p) = (sheetCharts j).symm p := by
    fin_cases j
    · rfl
    · exact ThinPartPromotedSheets.charts_swap firstInclusion firstInclusion_openEmbedding
        F first_flip p hp
  have hC := ThinPartSheetAtlasTransport.family_maximal sheetCharts T ht 0 hc0 B hMove
  have hMetric (j : Fin 2) (p : ThinPartFermi.Plane) (hp : p ∈ T)
      (u v : ThinPartFermi.Plane) :=
    ThinPartSheetMetricTransport.transported_metric G.projection G.localDiffeo HG (sheetCharts 0) hc0 H
      (fun q hq => hDiff q (by rwa [ht 0] at hq))
      (fun q hq => hLift q (by rwa [ht 0] at hq))
      (sheetCharts j) ((ht 0).trans (ht j).symm) (B j) (hB j)
      (fun q hq => hMove j q (by rwa [ht j] at hq)) p (by rwa [ht j]) u v
  have hValue (j : Fin 2) (p : ThinPartFermi.Plane) (hp : p ∈ T) :
      f ((sheetCharts j).symm p) = f ((sheetCharts 0).symm p) := by
    rw [← hMove j p hp]
    fin_cases j
    · rfl
    · exact hEven p hp
  have hIntegral := ThinPartSheetBudgets.finite_sheet_integral G.group G.disjoint
    G.projection G.quotient G.projection_eq G.localDiffeo HG sheetCharts T ht piF
    (ThinPartPromotedSheets.charts_projection firstInclusion firstInclusion_openEmbedding
      piF piF_sheet)
    (ThinPartPromotedSheets.charts_coverage firstInclusion firstInclusion_openEmbedding
      piF piF_sheet piF_range)
    hC (ThinPartPromotedSheets.charts_disjoint firstInclusion firstInclusion_openEmbedding)
    (coefficient H) (fun p => f ((sheetCharts 0).symm p)) (fun p _ => coefficient_nonneg H p)
    hMetric f hf hValue
  refine ⟨H, hInj, hAnalytic, hLift, ?_⟩
  rw [← preimage_chamber]
  simpa only [Fintype.card_fin, Nat.cast_ofNat] using hIntegral

/-- The double-cover budgets of the actual trial components over the first-copy sheet. -/
theorem first_sheet_budgets {J : Type*} (s : Finset J) (coef : J → ℝ) (a b : J → ℕ)
    (c d : J → Fin 2) :
    letI : RiemannianBundle (fun p : Space => TangentSpace P p) := gR
    letI := ThinPartSourceMetricRegularity.source_analytic_bundle G.projection G.localDiffeo HG
      (ThinPartCurvatureIntegral.source_surjective G.group G.projection G.quotient G.projection_eq)
    letI : IsContMDiffRiemannianBundle P 1 ThinPartFermi.Plane
        (fun y : Space => TangentSpace P y) :=
      IsContMDiffRiemannianBundle.of_le (show (1 : ℕ∞ω) ≤ ω by simp)
    ∀ sigma : ℝ, ∃ H : ℂ → ℍ, Set.InjOn H D ∧ (∀ w ∈ D, ContMDiffAt CC CC ω H w) ∧
      (∀ p ∈ T, G.projection (planeLift H p) = (fsheet).symm p) ∧
      (∫ y in piF ⁻¹' T, ThinPartChamberBudgets.massDensity
          (fun n => T3NativeTrialLaws.component s coef a b c d n) y ∂μN) =
        2 * (∑ n, ∫ p in T, coefficient H p *
          (T3NativeTrialLaws.component s coef a b c d n ((fsheet).symm p)) ^ 2) ∧
      (∫ y in piF ⁻¹' T, ThinPartChamberBudgets.energyDensity G.group G.disjoint G.quotient
          (fun n => T3NativeTrialLaws.component s coef a b c d n) y ∂μN) =
        2 * (∑ n, ∫ p in T,
          (fderiv ℝ (T3NativeTrialLaws.component s coef a b c d n ∘ (fsheet).symm) p (1, 0)) ^ 2 +
          (fderiv ℝ (T3NativeTrialLaws.component s coef a b c d n ∘ (fsheet).symm) p (0, 1)) ^ 2) ∧
      (∫ y in piF ⁻¹' T, ThinPartChamberBudgets.residualDensity G.group G.disjoint G.quotient
          (fun n => T3NativeTrialLaws.component s coef a b c d n) sigma y ∂μN) =
        2 * (∑ n, ∫ p in T, coefficient H p *
          (ThinPartConformalLaplacian.flatLaplacian
              (T3NativeTrialLaws.component s coef a b c d n ∘ (fsheet).symm) p / coefficient H p -
            sigma * T3NativeTrialLaws.component s coef a b c d n ((fsheet).symm p)) ^ 2) := by
  letI : RiemannianBundle (fun p : Space => TangentSpace P p) := gR
  letI := ThinPartSourceMetricRegularity.source_analytic_bundle G.projection G.localDiffeo HG
    (ThinPartCurvatureIntegral.source_surjective G.group G.projection G.quotient G.projection_eq)
  letI : IsContMDiffRiemannianBundle P 1 ThinPartFermi.Plane
      (fun y : Space => TangentSpace P y) :=
    IsContMDiffRiemannianBundle.of_le (show (1 : ℕ∞ω) ≤ ω by simp)
  intro sigma
  exact ThinPartCoverAtlasCompatibility.branch_sheet_budgets G.projection G.localDiffeo
    (T3NativeWPCover.complex_localDiffeo G) HG G.group G.disjoint G.quotient G.projection_eq
    firstInclusion firstInclusion_openEmbedding first_sheet_chart_maximal piF piF_sheet piF_range
    NativeChamberSheetBudgets.hyperellipticDiffeo first_flip
    (fun n => T3NativeTrialLaws.component s coef a b c d n)
    (fun n => T3NativeTrialLaws.component_smooth s coef a b c d n)
    (fun n y => NativeChamberSheetBudgets.component_even s coef a b c d n y) sigma

/-- S5b: the smooth metric gradient density of the trial components is, pointwise, the literal
coefficient density of `hch`. -/
theorem energy_density_eq {J : Type*} (s : Finset J) (coef : J → ℝ) (a b : J → ℕ)
    (c d : J → Fin 2) (y : Space) :
    letI : RiemannianBundle (fun p : Space => TangentSpace P p) := gR
    ThinPartChamberBudgets.energyDensity G.group G.disjoint G.quotient
        (fun n => T3NativeTrialLaws.component s coef a b c d n) y =
      ∑ n : Fin 3, 4 * ‖SmoothFrame.coefficient (EquivariantEnergy.values s coef a b c d)
        (EquivariantEnergy.smooth_values s coef a b c d) MeasurableFrame.canonicalCover G.rho
        (EquivariantEnergy.column n) y‖ ^ 2 := by
  letI : RiemannianBundle (fun p : Space => TangentSpace P p) := gR
  have hfun : (fun n : Fin 3 => T3NativeTrialLaws.component s coef a b c d n) =
      fun n => EquivariantEnergy.values s coef a b c d (EquivariantEnergy.column n) :=
    funext (fun n => funext (fun p => (EquivariantEnergy.column_value s coef a b c d n p).symm))
  rw [hfun]
  exact NativeChamberFirstSheetGeneric.coefficient_energy_density (g0 := G.metric)
    MeasurableFrame.canonicalCover G.rho G.compatible G.assembled G.group G.disjoint
    G.projection G.quotient G.projection_eq G.localDiffeo HG
    (EquivariantEnergy.values s coef a b c d) (EquivariantEnergy.smooth_values s coef a b c d)
    EquivariantEnergy.column y

/-- S5c: the two OPEN record-chamber integrals of `hch`, on the SAME G and native volume νN,
are twice planar integrals over the chamber domain of an actual branch H. -/
theorem open_chamber_budgets {J : Type*} (s : Finset J) (coef : J → ℝ) (a b : J → ℕ)
    (c d : J → Fin 2) :
    letI : RiemannianBundle (fun p : Space => TangentSpace P p) := gR
    letI := ThinPartSourceMetricRegularity.source_analytic_bundle G.projection G.localDiffeo HG
      (ThinPartCurvatureIntegral.source_surjective G.group G.projection G.quotient G.projection_eq)
    letI : IsContMDiffRiemannianBundle P 1 ThinPartFermi.Plane
        (fun y : Space => TangentSpace P y) :=
      IsContMDiffRiemannianBundle.of_le (show (1 : ℕ∞ω) ≤ ω by simp)
    ∃ H : ℂ → ℍ, Set.InjOn H D ∧ (∀ w ∈ D, ContMDiffAt CC CC ω H w) ∧
      (∀ p ∈ T, G.projection (planeLift H p) = (fsheet).symm p) ∧
      (∫ y in ThinPartCoordinateChambers.sourceChamber crd,
          ∑ n : Fin 3, T3NativeTrialLaws.component s coef a b c d n y ^ 2 ∂νN) =
        2 * (∑ n : Fin 3, ∫ p in T, coefficient H p *
          (T3NativeTrialLaws.component s coef a b c d n ((fsheet).symm p)) ^ 2) ∧
      (∫ y in ThinPartCoordinateChambers.sourceChamber crd,
          ∑ n : Fin 3, 4 * ‖SmoothFrame.coefficient (EquivariantEnergy.values s coef a b c d)
            (EquivariantEnergy.smooth_values s coef a b c d) MeasurableFrame.canonicalCover G.rho
            (EquivariantEnergy.column n) y‖ ^ 2 ∂νN) =
        2 * (∑ n : Fin 3, ∫ p in T,
          (fderiv ℝ (T3NativeTrialLaws.component s coef a b c d n ∘ (fsheet).symm) p (1, 0)) ^ 2 +
          (fderiv ℝ (T3NativeTrialLaws.component s coef a b c d n ∘ (fsheet).symm) p (0, 1)) ^ 2) := by
  letI : RiemannianBundle (fun p : Space => TangentSpace P p) := gR
  letI := ThinPartSourceMetricRegularity.source_analytic_bundle G.projection G.localDiffeo HG
    (ThinPartCurvatureIntegral.source_surjective G.group G.projection G.quotient G.projection_eq)
  letI : IsContMDiffRiemannianBundle P 1 ThinPartFermi.Plane
      (fun y : Space => TangentSpace P y) :=
    IsContMDiffRiemannianBundle.of_le (show (1 : ℕ∞ω) ≤ ω by simp)
  obtain ⟨H, hinj, han, hlift, hmass, hen, -⟩ := first_sheet_budgets G s coef a b c d 0
  have hv : νN = μN := T3NativeWPMeasure.native_volume G
  refine ⟨H, hinj, han, hlift, ?_, ?_⟩
  · rw [hv, ← preimage_chamber]
    simpa only [ThinPartChamberBudgets.massDensity] using hmass
  · rw [hv, ← preimage_chamber]
    refine Eq.trans ?_ hen
    exact integral_congr_ae (Filter.Eventually.of_forall
      (fun y => (energy_density_eq G s coef a b c d y).symm))

end Bolza.NativeChamberFirstSheet

run_cmd do
  for n in [
    ``Bolza.NativeChamberFirstSheetGeneric.coefficient_energy_density,
    ``Bolza.NativeChamberFirstSheet.firstInclusion_openEmbedding,
    ``Bolza.NativeChamberFirstSheet.first_sheet_chart_maximal,
    ``Bolza.NativeChamberFirstSheet.piF,
    ``Bolza.NativeChamberFirstSheet.piF_sheet,
    ``Bolza.NativeChamberFirstSheet.piF_range,
    ``Bolza.NativeChamberFirstSheet.first_flip,
    ``Bolza.NativeChamberFirstSheet.domain_chamber,
    ``Bolza.NativeChamberFirstSheet.first_coordinates,
    ``Bolza.NativeChamberFirstSheet.infinity_not_chamber,
    ``Bolza.NativeChamberFirstSheet.preimage_chamber,
    ``Bolza.NativeChamberFirstSheet.first_sheet_signed_integral,
    ``Bolza.NativeChamberFirstSheet.first_sheet_budgets,
    ``Bolza.NativeChamberFirstSheet.energy_density_eq,
    ``Bolza.NativeChamberFirstSheet.open_chamber_budgets] do
    let info ← Lean.getConstInfo n
    if info.type.hasSorry then Lean.throwError m!"{n}: recovery in TYPE"
    if let some value := info.value? then
      if value.hasSorry then Lean.throwError m!"{n}: recovery in VALUE"

#print axioms Bolza.NativeChamberFirstSheetGeneric.coefficient_energy_density
#print axioms Bolza.NativeChamberFirstSheet.firstInclusion_openEmbedding
#print axioms Bolza.NativeChamberFirstSheet.first_sheet_chart_maximal
#print axioms Bolza.NativeChamberFirstSheet.piF
#print axioms Bolza.NativeChamberFirstSheet.piF_sheet
#print axioms Bolza.NativeChamberFirstSheet.piF_range
#print axioms Bolza.NativeChamberFirstSheet.first_flip
#print axioms Bolza.NativeChamberFirstSheet.domain_chamber
#print axioms Bolza.NativeChamberFirstSheet.first_coordinates
#print axioms Bolza.NativeChamberFirstSheet.infinity_not_chamber
#print axioms Bolza.NativeChamberFirstSheet.preimage_chamber
#print axioms Bolza.NativeChamberFirstSheet.first_sheet_signed_integral
#print axioms Bolza.NativeChamberFirstSheet.first_sheet_budgets
#print axioms Bolza.NativeChamberFirstSheet.energy_density_eq
#print axioms Bolza.NativeChamberFirstSheet.open_chamber_budgets
