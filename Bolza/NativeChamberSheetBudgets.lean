/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.NativeChamberSheetChart
public import Bolza.T3NativeTrialLaws
public import Bolza.T3NativeWPGenerators

/-! Double-cover budgets of the actual trial components over the record chamber.

* S2 `pi`, `pi_sheet`, `pi_range`: the x-coordinate of the first affine copy (a value outside
  the chamber elsewhere); `pi ⁻¹' T ⊆ range sheetInclusion`.
* S3 `hyperellipticDiffeo`: the actual hyperelliptic involution `reciprocal ∘ reciprocal` as
  a complex analytic diffeomorphism; `hyperelliptic_flip`: it acts on the first copy as
  `(x, y) ↦ (x, -y)`.
* S4 `component_even`: every actual trial component is invariant under it
  (`EquivariantTrial.deck_invariant`).
* `native_sheet_budgets`: `ThinPartCoverAtlasCompatibility.branch_sheet_budgets` on the SAME G
  (projection, real and complex cover, metric law, native volume), with the sheet chart of
  `NativeChamberSheetChart` and the components of ANY trial table. There is an actual branch
  H of the cover over the chamber with

      ∫_{pi⁻¹ T} ∑ₙ componentₙ² dμN = 2 ∑ₙ ∫_T coefficient H · (componentₙ ∘ sheet⁻¹)²,
      ∫_{pi⁻¹ T} ∑ₙ |grad componentₙ|² dμN = 2 ∑ₙ ∫_T |∇(componentₙ ∘ sheet⁻¹)|²,

  and the residual identity of the generic endpoint.

Not proved here (step S5): `pi⁻¹ T` equals `crd⁻¹ openChamber` up to the measure, μN equals
νN, the energy density equals `∑ 4‖coefₙ‖²`, the closed-chamber walls, the identification of
`coefficient H` with the record metric (duty D1), and any numerical value.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
namespace Bolza.NativeChamberSheetBudgets
open Set Topology Filter MeasureTheory Bundle
open scoped ContDiff Manifold UpperHalfPlane ENNReal
open GluedCurve CurveAtlas NativeChamberSheetChart ThinPartUniformizingCoefficient

local notation "CC" => 𝓘(ℂ,ℂ)
local notation "P" => 𝓘(ℝ,ThinPartFermi.Plane)
local notation "D" => ThinPartChamberTopology.domain
local notation "T" => ThinPartRealModel.coordinates '' D
attribute [local instance] T3AxialBaseline.sourcePseudoMetric
  T3AxialBaseline.sourceCharts T3AxialBaseline.sourceManifold

/-- S2: the x-coordinate of the first affine copy; elsewhere a value outside the chamber. -/
def pi (y : Space) : ThinPartFermi.Plane := by
  classical
  exact if h : ∃ p : ThinPartChamberSheets.Affine, sheetInclusion p = y then
    ThinPartRealModel.coordinates (Classical.choose h).val.1
  else ThinPartRealModel.coordinates 0

theorem pi_sheet (p : ThinPartChamberSheets.Affine) :
    pi (sheetInclusion p) = ThinPartRealModel.coordinates p.val.1 := by
  have hex : ∃ q : ThinPartChamberSheets.Affine, sheetInclusion q = sheetInclusion p := ⟨p, rfl⟩
  unfold pi
  rw [dif_pos hex, sheetInclusion_openEmbedding.injective (Classical.choose_spec hex)]

theorem pi_range : pi ⁻¹' T ⊆ range sheetInclusion := by
  intro y hy
  by_contra hn
  have hn' : ¬ ∃ p : ThinPartChamberSheets.Affine, sheetInclusion p = y := hn
  have hval : pi y = ThinPartRealModel.coordinates 0 := by
    unfold pi
    rw [dif_neg hn']
  have hy' : pi y ∈ T := hy
  rw [hval] at hy'
  obtain ⟨z, hz, hze⟩ := hy'
  have hz0 : z = 0 := ThinPartRealModel.coordinates.injective hze
  rw [hz0] at hz
  simp [ThinPartChamberTopology.domain] at hz

/-- S3: the actual hyperelliptic involution `reciprocal ∘ reciprocal`, complex analytic. -/
def hyperellipticDiffeo : Diffeomorph CC CC Space Space ω :=
  (T3NativeWPGenerators.complexDiffeomorph GeneratorTransport.Generator.reciprocal).trans
    (T3NativeWPGenerators.complexDiffeomorph GeneratorTransport.Generator.reciprocal)

theorem hyperellipticDiffeo_apply (y : Space) :
    hyperellipticDiffeo y = GlobalReciprocal.hyperelliptic y := rfl

theorem hyperelliptic_flip (p : ThinPartChamberSheets.Affine) :
    hyperellipticDiffeo (sheetInclusion p) = sheetInclusion (ThinPartPromotedSheets.flip p) := by
  rw [hyperellipticDiffeo_apply]
  change GlobalReciprocal.hyperelliptic (inclusion true (toCurve p)) = _
  rw [GlobalReciprocal.square_restriction]
  rfl

/-- S4: every actual trial component is even under the hyperelliptic involution. -/
theorem component_even {J : Type*} (s : Finset J) (coef : J → ℝ) (a b : J → ℕ)
    (c d : J → Fin 2) (n : Fin 3) (y : Space) :
    T3NativeTrialLaws.component s coef a b c d n (hyperellipticDiffeo y) =
      T3NativeTrialLaws.component s coef a b c d n y := by
  change EquivariantTrial.trial s coef a b c d (GlobalReciprocal.hyperelliptic y) n =
    EquivariantTrial.trial s coef a b c d y n
  rw [EquivariantTrial.deck_invariant]

variable (G : WPNativeBolzaEvaluation.Geometry)
local notation "gR" => LocalMaximalityModelMetric.bundle (gC:=G.metric)
local notation "HG" => LocalMaximalityCurveDensityRegularity.cover_isometry
  G.metric G.projection G.localDiffeo G.pullback
local notation "μN" => ThinPartSourceVolume.metricVolume G.group G.disjoint G.quotient
local notation "sheet" => ThinPartPromotedSheets.charts sheetInclusion sheetInclusion_openEmbedding 0

/-- The double-cover budgets of the actual trial components over the record chamber. -/
theorem native_sheet_budgets {J : Type*} (s : Finset J) (coef : J → ℝ) (a b : J → ℕ)
    (c d : J → Fin 2) :
    letI : RiemannianBundle (fun p : Space => TangentSpace P p) := gR
    letI := ThinPartSourceMetricRegularity.source_analytic_bundle G.projection G.localDiffeo HG
      (ThinPartCurvatureIntegral.source_surjective G.group G.projection G.quotient G.projection_eq)
    letI : IsContMDiffRiemannianBundle P 1 ThinPartFermi.Plane
        (fun y : Space => TangentSpace P y) :=
      IsContMDiffRiemannianBundle.of_le (show (1 : ℕ∞ω) ≤ ω by simp)
    ∀ sigma : ℝ, ∃ H : ℂ → ℍ, Set.InjOn H D ∧ (∀ w ∈ D, ContMDiffAt CC CC ω H w) ∧
      (∀ p ∈ T, G.projection (planeLift H p) = (sheet).symm p) ∧
      (∫ y in pi ⁻¹' T, ThinPartChamberBudgets.massDensity
          (fun n => T3NativeTrialLaws.component s coef a b c d n) y ∂μN) =
        2 * (∑ n, ∫ p in T, coefficient H p *
          (T3NativeTrialLaws.component s coef a b c d n ((sheet).symm p)) ^ 2) ∧
      (∫ y in pi ⁻¹' T, ThinPartChamberBudgets.energyDensity G.group G.disjoint G.quotient
          (fun n => T3NativeTrialLaws.component s coef a b c d n) y ∂μN) =
        2 * (∑ n, ∫ p in T,
          (fderiv ℝ (T3NativeTrialLaws.component s coef a b c d n ∘ (sheet).symm) p (1, 0)) ^ 2 +
          (fderiv ℝ (T3NativeTrialLaws.component s coef a b c d n ∘ (sheet).symm) p (0, 1)) ^ 2) ∧
      (∫ y in pi ⁻¹' T, ThinPartChamberBudgets.residualDensity G.group G.disjoint G.quotient
          (fun n => T3NativeTrialLaws.component s coef a b c d n) sigma y ∂μN) =
        2 * (∑ n, ∫ p in T, coefficient H p *
          (ThinPartConformalLaplacian.flatLaplacian
              (T3NativeTrialLaws.component s coef a b c d n ∘ (sheet).symm) p / coefficient H p -
            sigma * T3NativeTrialLaws.component s coef a b c d n ((sheet).symm p)) ^ 2) := by
  letI : RiemannianBundle (fun p : Space => TangentSpace P p) := gR
  letI := ThinPartSourceMetricRegularity.source_analytic_bundle G.projection G.localDiffeo HG
    (ThinPartCurvatureIntegral.source_surjective G.group G.projection G.quotient G.projection_eq)
  letI : IsContMDiffRiemannianBundle P 1 ThinPartFermi.Plane
      (fun y : Space => TangentSpace P y) :=
    IsContMDiffRiemannianBundle.of_le (show (1 : ℕ∞ω) ≤ ω by simp)
  intro sigma
  exact ThinPartCoverAtlasCompatibility.branch_sheet_budgets G.projection G.localDiffeo
    (T3NativeWPCover.complex_localDiffeo G) HG G.group G.disjoint G.quotient G.projection_eq
    sheetInclusion sheetInclusion_openEmbedding sheet_chart_maximal pi pi_sheet pi_range
    hyperellipticDiffeo hyperelliptic_flip
    (fun n => T3NativeTrialLaws.component s coef a b c d n)
    (fun n => T3NativeTrialLaws.component_smooth s coef a b c d n)
    (fun n y => component_even s coef a b c d n y) sigma

end Bolza.NativeChamberSheetBudgets

run_cmd do
  for n in [
    ``Bolza.NativeChamberSheetBudgets.pi,
    ``Bolza.NativeChamberSheetBudgets.pi_sheet,
    ``Bolza.NativeChamberSheetBudgets.pi_range,
    ``Bolza.NativeChamberSheetBudgets.hyperellipticDiffeo,
    ``Bolza.NativeChamberSheetBudgets.hyperelliptic_flip,
    ``Bolza.NativeChamberSheetBudgets.component_even,
    ``Bolza.NativeChamberSheetBudgets.native_sheet_budgets] do
    let info ← Lean.getConstInfo n
    if info.type.hasSorry then Lean.throwError m!"{n}: recovery in TYPE"
    if let some value := info.value? then
      if value.hasSorry then Lean.throwError m!"{n}: recovery in VALUE"

#print axioms Bolza.NativeChamberSheetBudgets.pi
#print axioms Bolza.NativeChamberSheetBudgets.pi_sheet
#print axioms Bolza.NativeChamberSheetBudgets.pi_range
#print axioms Bolza.NativeChamberSheetBudgets.hyperellipticDiffeo
#print axioms Bolza.NativeChamberSheetBudgets.hyperelliptic_flip
#print axioms Bolza.NativeChamberSheetBudgets.component_even
#print axioms Bolza.NativeChamberSheetBudgets.native_sheet_budgets
