/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.NativeChamberFirstSheet
public import Bolza.ThinPartStereographicVolume

/-! S5d: the walls of the closed record chamber are null for the native volume.

`hch` integrates the energy density over the CLOSED chamber `crd⁻¹ closedChamber` and the mass
density over the OPEN chamber `sourceChamber crd`. This module proves that the difference is
null on the SAME G, so S5c (`open_chamber_budgets`) also holds with the closed energy side.

Route: the generic `ThinPartStereographicVolume.source_walls_null` (accepted earlier, no
measure law assumed), instantiated with actual data.
* `Jw = (crd₁, crd₂, crd₀)`. On the first affine copy `Jw = stereo x` (`Jw_first`, from
  `NativeChamberFirstSheet.first_coordinates`).
* Charts: the first-copy graph charts `CurveAtlas.chart false (.graph a hy)` (coordinate x),
  promoted by `ThinPartRealModel.chart`; they lie in the real atlas (`graphChart_mem`) and
  `Jw ∘ chart⁻¹ = stereo` on their targets (`graphChart_coord`). A countable subfamily covers
  the same set (`countable_cover`, second countability of `Space`).
* Exceptional set: `infinity` and the first-copy points with `y = 0` (finitely many, roots of
  `x⁵ - x`; `branch_finite`).
* `coordinate_walls_null`: all zero, equal and opposite-coordinate walls have native measure zero.
* `integral_48_of_labels`: a signed integrable density invariant under the realized labels on
  the regular locus has total integral 48 times its native chamber integral.
* `walls_null`: `μN (crd⁻¹ closedChamber \ sourceChamber crd) = 0`; the closed chamber minus the
  open chamber lies in the walls `{Jw₁ = 0} ∪ {Jw₁ = Jw₀} ∪ {Jw₀ = Jw₂}`.
* `closed_ae_open`, `closed_integral_eq`: the two chamber sets are νN-a.e. equal, so their set
  integrals agree for every integrand.
* `closed_chamber_budgets`: `open_chamber_budgets` with the closed chamber on the energy side,
  i.e. the exact sets of `hch`.

Not claimed: (D1) the record weight, (D2) the record values, any numerical value, β, cone/kernel
constants, family or WP. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace Bolza.NativeChamberWalls
open Set Topology Filter MeasureTheory Bundle
open scoped ContDiff Manifold UpperHalfPlane ENNReal InnerProductSpace
open GluedCurve CurveAtlas NativeChamberSheetChart ThinPartUniformizingCoefficient

local notation "CC" => 𝓘(ℂ,ℂ)
local notation "P" => 𝓘(ℝ,ThinPartFermi.Plane)
local notation "D" => ThinPartChamberTopology.domain
local notation "T" => ThinPartRealModel.coordinates '' D
local notation "crd" => SphereGeneratorAction.coordinates
local notation "fsheet" => ThinPartPromotedSheets.charts NativeChamberFirstSheet.firstInclusion
  NativeChamberFirstSheet.firstInclusion_openEmbedding 0

attribute [local instance] T3AxialBaseline.sourcePseudoMetric
  T3AxialBaseline.sourceCharts T3AxialBaseline.sourceManifold

/-- The reordering of `crd` that reads `stereo x` on the first affine copy. -/
def perm : Fin 3 → Fin 3 := ![1, 2, 0]

def Jw (y : Space) : ThinPartCoordinateChambers.V := fun i => crd y (perm i)

theorem Jw_measurable : Measurable Jw :=
  measurable_pi_iff.mpr (fun i => (VectorTrial.coordinate_continuous (perm i)).measurable)

theorem Jw_first (a : GluedCurve.Affine) :
    Jw (GluedCurve.inclusion false a) = ThinPartStereographicWalls.stereo a.val.1 := by
  funext i
  simp only [Jw, NativeChamberFirstSheet.first_coordinates]
  fin_cases i <;> rfl

/-- First-copy points off the branch locus. -/
abbrev Unbranched := {a : GluedCurve.Affine // a.val.2 ≠ 0}

/-- The actual first-copy graph chart at an unbranched point, as a real chart. -/
def graphChart (a : Unbranched) : OpenPartialHomeomorph Space ThinPartFermi.Plane :=
  ThinPartRealModel.chart (CurveAtlas.chart false (.graph a.1 a.2))

theorem graphChart_mem (a : Unbranched) :
    graphChart a ∈ IsManifold.maximalAtlas P ω Space :=
  IsManifold.subset_maximalAtlas
    (Set.mem_image_of_mem ThinPartRealModel.chart (CurveAtlas.chart_mem false (.graph a.1 a.2)))

theorem mem_graphChart (a : Unbranched) :
    GluedCurve.inclusion false a.1 ∈ (graphChart a).source := by
  rw [graphChart, ThinPartRealModel.chart_source, CurveAtlas.chart_source]
  exact ⟨a.1, (UnbranchedChart.center_mem _ _ a.1.property a.2).2, rfl⟩

theorem graphChart_coord (a : Unbranched) (p : ThinPartFermi.Plane)
    (hp : p ∈ (graphChart a).target) :
    Jw ((graphChart a).symm p) =
      ThinPartStereographicWalls.stereo (Complex.measurableEquivRealProd.symm p) := by
  rw [graphChart, ThinPartRealModel.chart_target, CurveAtlas.chart_target] at hp
  obtain ⟨z, hz, rfl⟩ := hp
  have h1 : (graphChart a).symm (ThinPartRealModel.coordinates z) =
      (CurveAtlas.chart false (.graph a.1 a.2)).symm z := by
    change (CurveAtlas.chart false (.graph a.1 a.2)).symm
      (ThinPartRealModel.coordinates.symm (ThinPartRealModel.coordinates z)) = _
    rw [ContinuousLinearEquiv.symm_apply_apply]
  have h2 : Complex.measurableEquivRealProd.symm (ThinPartRealModel.coordinates z) = z := by
    rfl
  rw [h1, h2, CurveAtlas.chart_inverse false _ z hz, Jw_first]
  rfl

/-- First-copy branch points: finitely many, since `y = 0` forces `x⁵ - x = 0`. -/
theorem branch_finite : {a : GluedCurve.Affine | a.val.2 = 0}.Finite := by
  have hp : (Polynomial.X ^ 5 - Polynomial.X : Polynomial ℂ) ≠ 0 := by
    intro h
    have h2 := congrArg (Polynomial.eval (2 : ℂ)) h
    norm_num at h2
  have hroots := Polynomial.finite_setOf_isRoot hp
  apply Set.Finite.of_finite_image (f := fun a : GluedCurve.Affine => a.val.1)
  · apply hroots.subset
    rintro _ ⟨a, ha, rfl⟩
    have hc : a.val.2 ^ 2 = a.val.1 ^ 5 - a.val.1 := a.property
    have ha' : a.val.2 = 0 := ha
    rw [ha'] at hc
    show Polynomial.eval a.val.1 (Polynomial.X ^ 5 - Polynomial.X) = 0
    simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X]
    rw [← hc]
    norm_num
  · intro a ha b hb hab
    have ha' : a.val.2 = 0 := ha
    have hb' : b.val.2 = 0 := hb
    exact Subtype.ext (Prod.ext hab (ha'.trans hb'.symm))

/-- Exceptional set: the added infinity point and the first-copy branch points. -/
def branchSet : Set Space :=
  {GluedCurve.infinity} ∪ GluedCurve.inclusion false '' {a : GluedCurve.Affine | a.val.2 = 0}

theorem branchSet_countable : branchSet.Countable :=
  (Set.countable_singleton _).union (branch_finite.countable.image _)

theorem countable_cover : ∃ S : Set Unbranched, S.Countable ∧
    ⋃ a ∈ S, (graphChart a).source = ⋃ a, (graphChart a).source := by
  haveI := LocalMaximalityCurveModelVolume.second_countable
  exact TopologicalSpace.isOpen_iUnion_countable _ (fun a => (graphChart a).open_source)

variable (G : WPNativeBolzaEvaluation.Geometry)
local notation "gR" => LocalMaximalityModelMetric.bundle (gC:=G.metric)
local notation "HG" => LocalMaximalityCurveDensityRegularity.cover_isometry
  G.metric G.projection G.localDiffeo G.pullback
local notation "μN" => ThinPartSourceVolume.metricVolume G.group G.disjoint G.quotient
local notation "νN" => LocalMaximalityCurveModelVolume.realAtlasVolume G.metric

/-- All coordinate zero, equality and opposite-equality walls have native measure zero. -/
theorem coordinate_walls_null :
    letI : RiemannianBundle (fun p : Space => TangentSpace P p) := gR
    (∀ i : Fin 3, μN {p | crd p i = 0} = 0) ∧
    (∀ i j : Fin 3, i ≠ j → μN {p | crd p i = crd p j} = 0) ∧
    (∀ i j : Fin 3, i ≠ j → μN {p | crd p i = -crd p j} = 0) := by
  letI : RiemannianBundle (fun p : Space => TangentSpace P p) := gR
  obtain ⟨S, hS, hU⟩ := countable_cover
  haveI : Countable S := hS.to_subtype
  have hcov : ∀ y, y ∈ branchSet ∨ ∃ k : S, y ∈ (graphChart k.1).source := by
    intro y
    rcases GluedCurve.point_cases y with ⟨a, rfl⟩ | rfl
    · by_cases ha : a.val.2 = 0
      · exact Or.inl (Set.mem_union_right _ ⟨a, ha, rfl⟩)
      · right
        have hy : GluedCurve.inclusion false a ∈ ⋃ b ∈ S, (graphChart b).source := by
          rw [hU]
          exact Set.mem_iUnion.mpr ⟨⟨a, ha⟩, mem_graphChart ⟨a, ha⟩⟩
        obtain ⟨b, hb, hyb⟩ := Set.mem_iUnion₂.mp hy
        exact ⟨⟨b, hb⟩, hyb⟩
    · exact Or.inl (Set.mem_union_left _ (Set.mem_singleton _))
  have hw := ThinPartStereographicVolume.source_walls_null G.group G.disjoint G.projection
    G.quotient G.projection_eq G.localDiffeo HG (fun k : S => graphChart k.1)
    (fun k => graphChart_mem k.1) branchSet branchSet_countable hcov Jw Jw_measurable
    (fun k p hp => graphChart_coord k.1 p hp)
  let back : Fin 3 → Fin 3 := ![2, 0, 1]
  have hback (i : Fin 3) : perm (back i) = i := by
    fin_cases i <;> rfl
  have hinj : Function.Injective back := fun i j h =>
    (hback i).symm.trans ((congrArg perm h).trans (hback j))
  have hJ (p : Space) (i : Fin 3) : Jw p (back i) = crd p i := by
    simp only [Jw, hback]
  refine ⟨?_, ?_, ?_⟩
  · intro i
    simpa only [hJ] using hw.1 (back i)
  · intro i j h
    simpa only [hJ] using hw.2.1 (back i) (back j) (fun e => h (hinj e))
  · intro i j h
    simpa only [hJ] using hw.2.2 (back i) (back j) (fun e => h (hinj e))

/-- S5d: the closed record chamber minus the open one is null for the native volume. -/
theorem walls_null :
    letI : RiemannianBundle (fun p : Space => TangentSpace P p) := gR
    μN (crd ⁻¹' NativeChamberEnergy.closedChamber \
      ThinPartCoordinateChambers.sourceChamber crd) = 0 := by
  letI : RiemannianBundle (fun p : Space => TangentSpace P p) := gR
  have hw := coordinate_walls_null G
  apply measure_mono_null
    (t := {y | crd y 2 = 0} ∪ {y | crd y 2 = crd y 1} ∪ {y | crd y 1 = crd y 0})
  · rintro y ⟨hc, ho⟩
    have hc' : 0 ≤ crd y 2 ∧ crd y 2 ≤ crd y 1 ∧ crd y 1 ≤ crd y 0 := hc
    have ho' : ¬ (0 < crd y 2 ∧ crd y 2 < crd y 1 ∧ crd y 1 < crd y 0) := by
      intro h
      exact ho ((ThinPartCoordinateChambers.chamber_iff _).2 h)
    simp only [Set.mem_union, Set.mem_setOf_eq]
    obtain ⟨h1, h2, h3⟩ := hc'
    by_cases a1 : crd y 2 = 0
    · exact Or.inl (Or.inl a1)
    by_cases a2 : crd y 2 = crd y 1
    · exact Or.inl (Or.inr a2)
    by_cases a3 : crd y 1 = crd y 0
    · exact Or.inr a3
    exact (ho' ⟨lt_of_le_of_ne h1 (Ne.symm a1), lt_of_le_of_ne h2 a2,
      lt_of_le_of_ne h3 a3⟩).elim
  · exact measure_union_null (measure_union_null (hw.1 2) (hw.2.1 2 1 (by decide)))
      (hw.2.1 1 0 (by decide))

/-- A signed integrable density invariant on the regular locus has total
integral 48 times its integral over the first-copy chamber preimage. -/
theorem integral_48_of_labels (f : Space → ℝ) :
    letI : RiemannianBundle (fun p : Space => TangentSpace P p) := gR
    Integrable f μN →
    (∀ g : ThinPartCoordinateChambers.Label, ∃ lift : Space ≃ₜ Space,
      (∀ p, crd (lift p) = ThinPartCoordinateChambers.motion g (crd p)) ∧
      MeasurePreserving (lift : Space → Space) μN μN ∧
      ∀ p, crd p ∈ ThinPartCoordinateChambers.regular → f (lift p) = f p) →
    (∫ p, f p ∂μN) = 48 * ∫ p in ThinPartCoordinateChambers.sourceChamber crd, f p ∂μN := by
  letI : RiemannianBundle (fun p : Space => TangentSpace P p) := gR
  intro hi hl
  choose lift hD hPres hInv using hl
  obtain ⟨h0, hp, hn⟩ := coordinate_walls_null G
  refine ThinPartCoordinateChambers.source_integral_48 μN crd
    NativeChamberLabels.coordinates_measurable (fun g => (lift g).toMeasurableEquiv)
    hD (fun g => MeasurePreserving.symm (lift g).toMeasurableEquiv (hPres g))
    h0 hp hn f hi ?_
  intro g q hq
  let p := (lift g).toMeasurableEquiv.symm q
  have hqp : lift g p = q := (lift g).toMeasurableEquiv.apply_symm_apply q
  have hmotion : crd q = ThinPartCoordinateChambers.motion g (crd p) := by
    rw [← hqp]
    exact hD g p
  have hreg : crd q ∈ ThinPartCoordinateChambers.regular :=
    ThinPartCoordinateChambers.chamber_regular (crd q) hq
  rw [hmotion] at hreg
  have hinv := hInv g p ((ThinPartCoordinateChambers.motion_regular_iff g (crd p)).mp hreg)
  rw [hqp] at hinv
  exact hinv.symm

/-- The closed and open record chambers agree νN-almost everywhere. -/
theorem closed_ae_open :
    letI : RiemannianBundle (fun p : Space => TangentSpace P p) := gR
    (crd ⁻¹' NativeChamberEnergy.closedChamber : Set Space) =ᵐ[νN]
      ThinPartCoordinateChambers.sourceChamber crd := by
  letI : RiemannianBundle (fun p : Space => TangentSpace P p) := gR
  have hv : νN = μN := T3NativeWPMeasure.native_volume G
  rw [hv, ae_eq_set]
  refine ⟨walls_null G, ?_⟩
  have hsub : ThinPartCoordinateChambers.sourceChamber crd ⊆
      crd ⁻¹' NativeChamberEnergy.closedChamber := by
    intro y hy
    have h := (ThinPartCoordinateChambers.chamber_iff _).1 hy
    show 0 ≤ crd y 2 ∧ crd y 2 ≤ crd y 1 ∧ crd y 1 ≤ crd y 0
    exact ⟨h.1.le, h.2.1.le, h.2.2.le⟩
  rw [Set.diff_eq_empty.mpr hsub, measure_empty]

/-- Set integrals over the closed and the open record chamber agree. -/
theorem closed_integral_eq (f : Space → ℝ) :
    letI : RiemannianBundle (fun p : Space => TangentSpace P p) := gR
    ∫ y in crd ⁻¹' NativeChamberEnergy.closedChamber, f y ∂νN =
      ∫ y in ThinPartCoordinateChambers.sourceChamber crd, f y ∂νN := by
  letI : RiemannianBundle (fun p : Space => TangentSpace P p) := gR
  exact setIntegral_congr_set (closed_ae_open G)

/-- S5c with the exact sets of `hch`: open chamber on the mass side, CLOSED chamber on the
energy side, each twice a planar integral over the chamber domain of ONE actual branch H. -/
theorem closed_chamber_budgets {J : Type*} (s : Finset J) (coef : J → ℝ) (a b : J → ℕ)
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
      (∫ y in crd ⁻¹' NativeChamberEnergy.closedChamber,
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
  obtain ⟨H, hinj, han, hlift, hmass, hen⟩ :=
    NativeChamberFirstSheet.open_chamber_budgets G s coef a b c d
  exact ⟨H, hinj, han, hlift, hmass, (closed_integral_eq G _).trans hen⟩

end Bolza.NativeChamberWalls

run_cmd do
  for n in [``Bolza.NativeChamberWalls.Jw_measurable,
      ``Bolza.NativeChamberWalls.Jw_first,
      ``Bolza.NativeChamberWalls.graphChart_mem,
      ``Bolza.NativeChamberWalls.mem_graphChart,
      ``Bolza.NativeChamberWalls.graphChart_coord,
      ``Bolza.NativeChamberWalls.branch_finite,
      ``Bolza.NativeChamberWalls.branchSet_countable,
      ``Bolza.NativeChamberWalls.countable_cover,
      ``Bolza.NativeChamberWalls.coordinate_walls_null,
      ``Bolza.NativeChamberWalls.walls_null,
      ``Bolza.NativeChamberWalls.integral_48_of_labels,
      ``Bolza.NativeChamberWalls.closed_ae_open,
      ``Bolza.NativeChamberWalls.closed_integral_eq,
      ``Bolza.NativeChamberWalls.closed_chamber_budgets] do
    let info ← Lean.getConstInfo n
    if info.type.hasSorry then Lean.throwError m!"{n}: recovery in TYPE"
    if let some value := info.value? then
      if value.hasSorry then Lean.throwError m!"{n}: recovery in VALUE"
#print axioms Bolza.NativeChamberWalls.Jw_measurable
#print axioms Bolza.NativeChamberWalls.graphChart_mem
#print axioms Bolza.NativeChamberWalls.mem_graphChart
#print axioms Bolza.NativeChamberWalls.branchSet_countable
#print axioms Bolza.NativeChamberWalls.Jw_first
#print axioms Bolza.NativeChamberWalls.graphChart_coord
#print axioms Bolza.NativeChamberWalls.branch_finite
#print axioms Bolza.NativeChamberWalls.countable_cover
#print axioms Bolza.NativeChamberWalls.coordinate_walls_null
#print axioms Bolza.NativeChamberWalls.walls_null
#print axioms Bolza.NativeChamberWalls.integral_48_of_labels
#print axioms Bolza.NativeChamberWalls.closed_ae_open
#print axioms Bolza.NativeChamberWalls.closed_integral_eq
#print axioms Bolza.NativeChamberWalls.closed_chamber_budgets
