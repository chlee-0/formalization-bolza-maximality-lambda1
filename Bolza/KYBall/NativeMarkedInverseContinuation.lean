/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.NativeMarkedDiskCoframe
import Bolza.KYBall.OctagonMarkedHolomorphic
import Bolza.KYBall.KYChamberCoordinateRadius
import Bolza.KYBall.KYSquareInverseGerm
import Bolza.KYBall.KYFrobeniusWronskian
import Bolza.WPDiskEmbedding
import Bolza.R2EOctagonBelyiSide.SphereComplex
import Mathlib.Analysis.Analytic.Uniqueness

/-! Continue one marked inverse germ through the open reflected chamber. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Bolza.KYBall.NativeMarkedInverseContinuation

open Set Filter Topology GluedCurve
open scoped UpperHalfPlane ContDiff Manifold
open WPNativeBolzaEvaluation (Geometry)
open R2EOctagonBelyiSide.NormalizedMap (Normalization octagonQuotient)
open R2FMetricTransport.Base (BiholomorphicComparison)
open NativeChamberFirstSheet (firstInclusion firstInclusion_openEmbedding first_sheet_apply)
open NativeMarkedDiskCoframe (diskMap)
open ThinPartCayleySchwarz (toDisk fromDisk fromDisk_toDisk)
open OctagonMarkedInterior (point)
open OctagonTriangleInteriors (reflectedRegion)
open KYInverseSchwarzRows (squareInverse)
open ThinPartVertexEulerIntegral (euler_analytic_halfplane)

local notation "CC" => 𝓘(ℂ, ℂ)
local notation "firstSheet" => ThinPartHolomorphicSheets.complexCharts
  firstInclusion firstInclusion_openEmbedding 0
local notation "realSheet" => ThinPartPromotedSheets.charts
  firstInclusion firstInclusion_openEmbedding 0
local notation "D" => ThinPartChamberTopology.domain

private theorem sheet_source : (firstSheet).source = (realSheet).source := by
  rw [ThinPartPromotedSheets.charts_source, ThinPartChamberSheets.real_sheet_source]
  rfl

/-- Use the same arithmetic disk chamber as the marked polynomial samples. -/
def chamber : Set ℂ := (fun z : ℍ => toDisk UpperHalfPlane.I z) '' reflectedRegion

theorem chamber_open : IsOpen chamber := by
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨z, hz, rfl⟩
  have hDisk := ThinPartCayleySchwarz.toDisk_lt UpperHalfPlane.I z
  have hFrom := (ThinPartCayleySchwarz.fromDisk_analyticAt UpperHalfPlane.I _ hDisk).continuousAt
  have hz' : fromDisk UpperHalfPlane.I (toDisk UpperHalfPlane.I z) ∈ reflectedRegion := by
    rwa [fromDisk_toDisk]
  filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hDisk,
    hFrom.eventually (OctagonReflectedClosure.reflectedRegion_open.mem_nhds hz')] with w hw hw'
  exact ⟨fromDisk UpperHalfPlane.I w, hw', WPDiskEmbedding.toDisk_fromDisk _ _ hw⟩

theorem chamber_preconnected : IsPreconnected chamber :=
  OctagonTriangleInteriors.reflectedRegion_preconnected.image _
    (ThinPartCayleySchwarz.toDisk_analytic _).continuous.continuousOn

variable (G : Geometry) {N : Normalization} (F : BiholomorphicComparison (octagonQuotient N))
variable (e : ℍ ≃ᵢ ℍ)

theorem diskMap_complex {ζ : ℂ} (hζ : ‖ζ‖ < 1)
    (he : e = 1 ∨ e = R2EOctagonBelyiSide.Action.rotation ^ 4) :
    ContMDiffAt CC CC ω (diskMap G F e) ζ := by
  let f := (OctagonMarkedDeveloping.comparisonIsometry G F : ℍ → ℍ) ∘ e
  let z := fromDisk UpperHalfPlane.I ζ
  have hf : ContMDiff CC CC ω f :=
    OctagonMarkedHolomorphic.marked_composition_holomorphic G F e he
  change ContMDiffAt CC CC ω (G.projection ∘ (f ∘ fromDisk UpperHalfPlane.I)) ζ
  exact ((T3NativeWPCover.complex_localDiffeo G).contMDiff (f z)).comp ζ
    ((hf z).comp ζ (ThinPartCayleySchwarz.fromDisk_analyticAt _ _ hζ))

/-- The affine coordinate on the native first sheet, read on the marked disk. -/
def coordinate : ℂ → ℂ := firstSheet ∘ diskMap G F e

private theorem mapsTo_sheet
    (hMap : MapsTo (point G F ∘ e) reflectedRegion (realSheet).source) :
    MapsTo (diskMap G F e) chamber (firstSheet).source := by
  rintro _ ⟨z, hz, rfl⟩
  rw [sheet_source, diskMap, fromDisk_toDisk]
  exact hMap hz

theorem coordinate_mem (hMap : MapsTo (point G F ∘ e) reflectedRegion (realSheet).source) :
    MapsTo (coordinate G F e) chamber D := by
  intro ζ hζ
  exact (firstSheet).map_source (mapsTo_sheet G F e hMap hζ)

theorem coordinate_analytic
    (he : e = 1 ∨ e = R2EOctagonBelyiSide.Action.rotation ^ 4)
    (hMap : MapsTo (point G F ∘ e) reflectedRegion (realSheet).source) :
    AnalyticOnNhd ℂ (coordinate G F e) chamber := by
  rintro _ ⟨z, hz, rfl⟩
  have hSrc := mapsTo_sheet G F e hMap (show toDisk UpperHalfPlane.I z ∈ chamber from ⟨z, hz, rfl⟩)
  have hChart := contMDiffAt_of_mem_maximalAtlas
    NativeChamberFirstSheet.first_sheet_chart_maximal hSrc
  exact (contMDiffAt_iff_contDiffAt.mp
    (hChart.comp _ (diskMap_complex G F e (ThinPartCayleySchwarz.toDisk_lt _ z) he))).analyticAt

/-- At any point of a first-copy graph chart, its affine coordinate and the
complex first-sheet coordinate have the same local readout. -/
theorem graph_coordinate_germ
    (he : e = 1 ∨ e = R2EOctagonBelyiSide.Action.rotation ^ 4)
    {a : Affine} {ha : a.val.2 ≠ 0} {ζ : ℂ} (hζ : ‖ζ‖ < 1)
    (hGraph : diskMap G F e ζ ∈ (CurveAtlas.chart false (.graph a ha)).source) :
    ((CurveAtlas.chart false (.graph a ha) : Space → ℂ) ∘ diskMap G F e)
      =ᶠ[𝓝 ζ] coordinate G F e := by
  let k := CurveAtlas.Kind.graph a ha
  have hChart : ∀ᶠ y in 𝓝 (diskMap G F e ζ),
      CurveAtlas.chart false k y = firstSheet y := by
    filter_upwards [(CurveAtlas.chart false k).open_source.mem_nhds hGraph] with y hy
    rw [CurveAtlas.chart_source] at hy
    obtain ⟨p, hp, rfl⟩ := hy
    have hp1 := first_sheet_apply (NativeChamberSheetChart.ofCurve p)
    rw [CurveAtlas.chart_apply, CurveAtlas.affine_at k ⟨p, hp⟩]
    exact hp1.symm
  have hEq : (CurveAtlas.chart false k : Space → ℂ) =ᶠ[𝓝 (diskMap G F e ζ)]
      (firstSheet : Space → ℂ) := hChart
  exact hEq.comp_tendsto (diskMap_complex G F e hζ he).continuousAt.tendsto

private theorem euler_argument {z : ℂ} (hz : z ∈ D) : (z ^ 4).re < 1 := by
  have h := KYChamberCoordinateRadius.norm_sq_le
    (show z ∈ ThinPartChamberTopology.closedRegion from ⟨hz.1.le, hz.2.1.le, hz.2.2.le⟩)
  have hsq : ‖z‖ ^ 2 < 1 := by
    have h3 : (1 : ℝ) < Real.sqrt 3 := Real.lt_sqrt_of_sq_lt (by norm_num)
    linarith
  have hz1 : ‖z‖ < 1 := by
    by_contra! hn
    nlinarith [norm_nonneg z]
  exact (Complex.re_le_norm _).trans_lt (by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hz1 (by decide))

set_option maxHeartbeats 800000 in
private theorem squareInverse_analytic (C : ℝ) {z : ℂ} (hz : (z ^ 4).re < 1) :
    AnalyticAt ℂ (squareInverse C) z := by
  let w := z ^ 4
  have hLower : KYInverseSchwarzRows.lowerEuler w ≠ 0 := by
    intro h
    apply KYFrobeniusWronskian.lower_ne hz
    unfold KYInverseSchwarzRows.lowerRow KYInverseSchwarzRows.gaugedRow
    change _ * KYInverseSchwarzRows.lowerEuler w = 0
    rw [h, mul_zero]
  have hP : AnalyticAt ℂ (fun v : ℂ => v ^ 4) z := analyticAt_id.pow 4
  have hLowerA : AnalyticAt ℂ KYInverseSchwarzRows.lowerEuler w :=
    euler_analytic_halfplane (1 / 8) (1 / 4) (7 / 8) (by norm_num) (by norm_num) (by norm_num) w hz
  have hUpperA : AnalyticAt ℂ KYInverseSchwarzRows.upperEuler w :=
    euler_analytic_halfplane (1 / 4) (3 / 8) (9 / 8) (by norm_num) (by norm_num) (by norm_num) w hz
  have hQuotAt : AnalyticAt ℂ (fun v => KYInverseSchwarzRows.upperEuler v /
      KYInverseSchwarzRows.lowerEuler v) w := hUpperA.div hLowerA hLower
  have hQuot := hQuotAt.comp (f := fun v : ℂ => v ^ 4) (x := z) hP
  have hc : AnalyticAt ℂ (fun _ : ℂ => (C : ℂ)⁻¹) z := analyticAt_const
  have hLinear : AnalyticAt ℂ (fun v : ℂ => v / (C : ℂ)) z := by
    simpa only [div_eq_mul_inv, Pi.mul_def, id_eq] using
      (analyticAt_id : AnalyticAt ℂ (id : ℂ → ℂ) z).mul hc
  exact hLinear.mul (hQuot.pow 2)

/-- One interior inverse germ propagates to the full marked arithmetic
disk chamber. -/
theorem inverse_germ_on_chamber (C : ℝ)
    (he : e = 1 ∨ e = R2EOctagonBelyiSide.Action.rotation ^ 4)
    (hMap : MapsTo (point G F ∘ e) reflectedRegion (realSheet).source)
    {ζ₀ : ℂ} (hζ₀ : ζ₀ ∈ chamber)
    (hStart : squareInverse C ∘ coordinate G F e =ᶠ[𝓝 ζ₀] fun w : ℂ => w ^ 2) :
    ∀ ζ ∈ chamber, squareInverse C ∘ coordinate G F e =ᶠ[𝓝 ζ] fun w : ℂ => w ^ 2 := by
  have hCoord := coordinate_analytic G F e he hMap
  have hLeft : AnalyticOnNhd ℂ (squareInverse C ∘ coordinate G F e) chamber := by
    intro ζ hζ
    have hDomain := coordinate_mem G F e hMap hζ
    exact (squareInverse_analytic C (euler_argument hDomain)).comp (hCoord ζ hζ)
  have hRight : AnalyticOnNhd ℂ (fun w : ℂ => w ^ 2) chamber := fun _ _ => analyticAt_id.pow 2
  have hEq := hLeft.eqOn_of_preconnected_of_eventuallyEq hRight chamber_preconnected hζ₀ hStart
  intro ζ hζ
  filter_upwards [chamber_open.mem_nhds hζ] with z hz
  exact hEq hz

/-- The literal Cayley samples belong to the same analytic
continuation domain. -/
theorem diskPoint_mem_chamber {p : ThinPartFermi.Plane} (hp : p ∈ KleinOctagonSquare.triangle) :
    KleinDiskCoframe.diskPoint p ∈ chamber := by
  have hd := KleinOctagonMirrorBijection.triangle_d_pos hp
  let z := OctagonKleinCayley.reflectedLift p hd
  have hz : z ∈ reflectedRegion := by
    apply (OctagonTriangleInteriors.mem_reflectedRegion_iff _).mpr
    apply (KleinOctagonMirrors.mem_region_iff _).mpr
    rwa [OctagonKleinCayley.coordinates_reflectedLift]
  exact ⟨z, hz, OctagonKleinCayley.cayley_reflectedLift p hd⟩

/-- Read the continued inverse in any native first-copy graph chart at a
marked sample. The coordinate germ uses the same physical disk map. -/
theorem inverse_germ_at_sample (C : ℝ)
    (he : e = 1 ∨ e = R2EOctagonBelyiSide.Action.rotation ^ 4)
    (hMap : MapsTo (point G F ∘ e) reflectedRegion (realSheet).source)
    {ζ₀ : ℂ} (hζ₀ : ζ₀ ∈ chamber)
    (hStart : squareInverse C ∘ coordinate G F e =ᶠ[𝓝 ζ₀] fun w : ℂ => w ^ 2)
    {p : ThinPartFermi.Plane} (hp : p ∈ KleinOctagonSquare.triangle)
    {a : Affine} {ha : a.val.2 ≠ 0}
    (hGraph : diskMap G F e (KleinDiskCoframe.diskPoint p) ∈
      (CurveAtlas.chart false (.graph a ha)).source) :
    squareInverse C ∘ ((CurveAtlas.chart false (.graph a ha) : Space → ℂ) ∘ diskMap G F e) =ᶠ[
      𝓝 (KleinDiskCoframe.diskPoint p)] fun w : ℂ => w ^ 2 := by
  have hMem := diskPoint_mem_chamber hp
  have hNorm : ‖KleinDiskCoframe.diskPoint p‖ < 1 := by
    obtain ⟨z, _, hz⟩ := hMem
    rw [← hz]
    exact ThinPartCayleySchwarz.toDisk_lt _ _
  have hGerm := graph_coordinate_germ G F e he hNorm hGraph
  have hEq : squareInverse C ∘ ((CurveAtlas.chart false (.graph a ha) : Space → ℂ) ∘ diskMap G F e)
      =ᶠ[𝓝 (KleinDiskCoframe.diskPoint p)] squareInverse C ∘ coordinate G F e :=
    hGerm.mono fun _ hw => congrArg (squareInverse C) hw
  exact hEq.trans (inverse_germ_on_chamber G F e C he hMap hζ₀ hStart _ hMem)

/-- The squared inverse law also holds at any finite point of the marked
closed chamber where the Euler argument is inside its analytic half-plane. -/
theorem inverse_value_at_finite_closure (C : ℝ)
    (hMap : MapsTo (point G F ∘ e) reflectedRegion (realSheet).source)
    (hInv : ∀ ζ ∈ chamber, squareInverse C ∘ coordinate G F e =ᶠ[𝓝 ζ] fun w : ℂ => w ^ 2)
    {z : ℍ} (hz : z ∈ closure reflectedRegion) {u : ℂ} (hu : (u ^ 4).re < 1)
    (hBranch : BranchProjection.branch (point G F (e z)) = (u : OnePoint ℂ)) :
    squareInverse C u = toDisk UpperHalfPlane.I z ^ 2 := by
  let branch : ℍ → OnePoint ℂ := BranchProjection.branch ∘ (point G F ∘ e)
  let finiteChart := R2EOctagonBelyiSide.SphereComplex.finiteChart
  let f : ℍ → ℂ := finiteChart ∘ branch
  have hBr : Continuous branch :=
    BranchProjection.branch_continuous.comp
      ((OctagonMarkedInterior.point_continuous G F).comp e.continuous)
  have hFinite : branch z ∈ finiteChart.source := by
    change BranchProjection.branch (point G F (e z)) ∈ finiteChart.source
    rw [hBranch]
    change (u : OnePoint ℂ) ∈ R2EOctagonBelyiSide.SphereComplex.finiteChart.source
    rw [R2EOctagonBelyiSide.SphereComplex.finiteChart_source, mem_compl_iff, mem_singleton_iff]
    exact (OnePoint.infty_ne_coe u).symm
  have hVal : f z = u := by
    change finiteChart (BranchProjection.branch (point G F (e z))) = u
    rw [hBranch]
    exact R2EOctagonBelyiSide.SphereComplex.finiteChart_coe u
  have hf : ContinuousAt f z :=
    (finiteChart.continuousAt hFinite).comp hBr.continuousAt
  have hAnalytic : AnalyticAt ℂ (squareInverse C) (f z) := by
    rw [hVal]
    exact squareInverse_analytic C hu
  have hLeft : ContinuousAt (squareInverse C ∘ f) z := hAnalytic.continuousAt.comp hf
  have hRight : Continuous (fun w : ℍ => toDisk UpperHalfPlane.I w ^ 2) :=
    (ThinPartCayleySchwarz.toDisk_analytic _).continuous.pow 2
  haveI := mem_closure_iff_nhdsWithin_neBot.mp hz
  have he : squareInverse C ∘ f =ᶠ[𝓝[reflectedRegion] z]
      (fun w : ℍ => toDisk UpperHalfPlane.I w ^ 2) := by
    filter_upwards [self_mem_nhdsWithin] with w hw
    have hwD : toDisk UpperHalfPlane.I w ∈ chamber := ⟨w, hw, rfl⟩
    have hSheet : point G F (e w) ∈ (realSheet).source := hMap hw
    rw [ThinPartPromotedSheets.charts_source] at hSheet
    obtain ⟨b, _, hb⟩ := hSheet
    have hDiskPoint : diskMap G F e (toDisk UpperHalfPlane.I w) = point G F (e w) := by
      rw [diskMap, fromDisk_toDisk] <;> rfl
    have hCoord : BranchProjection.branch (point G F (e w)) =
        ((coordinate G F e (toDisk UpperHalfPlane.I w)) : OnePoint ℂ) := by
      rw [coordinate, Function.comp_apply, hDiskPoint, ← hb, first_sheet_apply]
      exact BranchProjection.branch_first (NativeChamberSheetChart.toCurve b)
    change squareInverse C (finiteChart (BranchProjection.branch (point G F (e w)))) = _
    rw [hCoord, R2EOctagonBelyiSide.SphereComplex.finiteChart_coe]
    exact (hInv _ hwD).eq_of_nhds
  have hEq := tendsto_nhds_unique_of_eventuallyEq hLeft.continuousWithinAt
    hRight.continuousAt.continuousWithinAt he
  change squareInverse C (f z) = _ at hEq
  rwa [hVal] at hEq

end Bolza.KYBall.NativeMarkedInverseContinuation

#print axioms Bolza.KYBall.NativeMarkedInverseContinuation.diskMap_complex
#print axioms Bolza.KYBall.NativeMarkedInverseContinuation.coordinate_mem
#print axioms Bolza.KYBall.NativeMarkedInverseContinuation.coordinate_analytic
#print axioms Bolza.KYBall.NativeMarkedInverseContinuation.graph_coordinate_germ
#print axioms Bolza.KYBall.NativeMarkedInverseContinuation.inverse_germ_on_chamber
#print axioms Bolza.KYBall.NativeMarkedInverseContinuation.diskPoint_mem_chamber
#print axioms Bolza.KYBall.NativeMarkedInverseContinuation.inverse_germ_at_sample

#print axioms Bolza.KYBall.NativeMarkedInverseContinuation.inverse_value_at_finite_closure
