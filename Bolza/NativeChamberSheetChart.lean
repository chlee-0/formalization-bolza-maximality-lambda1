/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.ThinPartCoverAtlasCompatibility
public import Bolza.AnalyticAtlas

/-! The x-sheet over the chamber is a chart of the actual complex atlas (step S1 of the
double-cover reduction of the chamber premise `hch`).

`ThinPartChamberTopology.domain = {0 < Im x < Re x, |x|² + 2 Re x < 1}` is the image of the
open sphere chamber `{0 < Y < X < Z}` under `x = (X + iY)/(1 + Z)`. The existing generic
two-sheet endpoint `ThinPartCoverAtlasCompatibility.branch_sheet_budgets` needs, besides the
cover data, ONE actual input of atlas type: the first sheet chart
`complexCharts j hj 0` (coordinate x on `{x ∈ domain, y = root x}`) must belong to the
maximal complex atlas of the surface. This module proves that input on the actual glued
curve `GluedCurve.Space`, with `j = inclusion true`:

* `sheetInclusion`, `sheetInclusion_openEmbedding`: the affine copy `inclusion true`, read on
  the literal subtype `ThinPartChamberSheets.Affine` (same points, same topology).
* `sheet_chart_maximal`: `complexCharts sheetInclusion _ 0 ∈ maximalAtlas 𝓘(ℂ,ℂ) ω Space`.
  Near every point the sheet chart agrees with an actual `CurveAtlas` graph chart
  (`Kind.graph`, coordinate x): forward by `affine_at`, inverse by
  `UnbranchedChart.parameter_coordinate` (the two square roots agree near the center).

Not proved here: the projection `pi`, its coverage, the hyperelliptic swap, the trial
evenness, the set identity with the Lean chamber `crd⁻¹ openChamber`, the measure identity,
the closed-chamber walls, the identification of the planar weight with the record metric
(duty D1), or any numerical value. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Bolza.NativeChamberSheetChart
open Set Topology Filter
open scoped ContDiff Manifold
open GluedCurve CurveAtlas

local notation "CC" => 𝓘(ℂ,ℂ)
local notation "D" => ThinPartChamberTopology.domain

/-- The literal affine subtype of the chamber sheets as an actual affine curve point. -/
def toCurve (p : ThinPartChamberSheets.Affine) : GluedCurve.Affine := ⟨p.val, p.property⟩

def ofCurve (p : GluedCurve.Affine) : ThinPartChamberSheets.Affine := ⟨p.val, p.property⟩

/-- Same points and the same subspace topology. -/
def affineHomeomorph : ThinPartChamberSheets.Affine ≃ₜ GluedCurve.Affine where
  toFun := toCurve
  invFun := ofCurve
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_subtypeVal.subtype_mk _
  continuous_invFun := continuous_subtypeVal.subtype_mk _

/-- The first affine copy of the actual glued curve. -/
def sheetInclusion : ThinPartChamberSheets.Affine → Space :=
  fun p => inclusion true (toCurve p)

theorem sheetInclusion_openEmbedding : IsOpenEmbedding sheetInclusion :=
  (inclusion_openEmbedding true).comp affineHomeomorph.isOpenEmbedding

theorem sheet_apply (p : ThinPartChamberSheets.Affine) :
    ThinPartHolomorphicSheets.complexCharts sheetInclusion sheetInclusion_openEmbedding 0
      (sheetInclusion p) = p.val.1 := by
  change ((ThinPartChamberSheets.chart ((0 : Fin 2) == 1)).lift_openEmbedding
    sheetInclusion_openEmbedding) (sheetInclusion p) = _
  rw [OpenPartialHomeomorph.lift_openEmbedding_apply]
  rfl

theorem sheet_symm (z : ℂ) :
    (ThinPartHolomorphicSheets.complexCharts sheetInclusion sheetInclusion_openEmbedding 0).symm z =
      sheetInclusion (ThinPartChamberSheets.parameter false z) := rfl

/-- The x-sheet over the chamber is an actual complex chart of the glued curve. -/
theorem sheet_chart_maximal :
    ThinPartHolomorphicSheets.complexCharts sheetInclusion sheetInclusion_openEmbedding 0 ∈
      IsManifold.maximalAtlas CC ω Space := by
  rw [IsManifold.mem_maximalAtlas_iff_contMDiffOn]
  constructor
  · intro y hy
    have hy' : y ∈ sheetInclusion '' (ThinPartChamberSheets.chart false).source := hy
    obtain ⟨p, hp, rfl⟩ := hy'
    have hp' : p ∈ ThinPartChamberSheets.source false := hp
    have hy0 : (toCurve p).val.2 ≠ 0 := by
      change p.val.2 ≠ 0
      rw [ThinPartChamberSheets.sheet_identity false p hp']
      exact ThinPartChamberSheets.value_nonzero false _
    let k : Kind := .graph (toCurve p) hy0
    have hye : sheetInclusion p ∈ (chart true k).source := by
      rw [chart_source]
      exact ⟨toCurve p, (UnbranchedChart.center_mem _ _ (toCurve p).property hy0).2, rfl⟩
    have heq : (ThinPartHolomorphicSheets.complexCharts sheetInclusion
        sheetInclusion_openEmbedding 0 : Space → ℂ) =ᶠ[𝓝 (sheetInclusion p)] chart true k := by
      filter_upwards [(chart true k).open_source.mem_nhds hye] with y' hy'
      rw [chart_source] at hy'
      obtain ⟨r, hr, rfl⟩ := hy'
      have h1 := sheet_apply (ofCurve r)
      have h2 : r.val.1 = chart true k (inclusion true r) := by
        rw [chart_apply]
        exact (affine_at k ⟨r, hr⟩).symm
      exact h1.trans h2
    exact ((contMDiffAt_of_mem_maximalAtlas
      (IsManifold.subset_maximalAtlas (chart_mem true k)) hye).congr_of_eventuallyEq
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
    have hze : z ∈ (chart true k).target := by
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
    have heq : (ThinPartHolomorphicSheets.complexCharts sheetInclusion
        sheetInclusion_openEmbedding 0).symm =ᶠ[𝓝 z] (chart true k).symm := by
      filter_upwards [ThinPartChamberTopology.domain_open.mem_nhds hzD,
        (UnbranchedChart.base_open _).mem_nhds hzb,
        hcont.eventually (isOpen_compl_singleton.mem_nhds hne)] with w hwD hwb hwne
      rw [sheet_symm, chart_inverse true k w hwb]
      change inclusion true (toCurve (ThinPartChamberSheets.parameter false w)) = _
      congr 1
      apply Subtype.ext
      change (ThinPartChamberSheets.parameter false w).val =
        UnbranchedChart.parametrization q.val.2 w
      rw [ThinPartChamberSheets.parameter_val false w hwD]
      exact (UnbranchedChart.parameter_coordinate q.val.2 hq2
        (w, ThinPartChamberSheets.value false w)
        ⟨ThinPartChamberSheets.value_square false w hwD, hwb, hwne⟩).symm
    exact ((contMDiffAt_symm_of_mem_maximalAtlas
      (IsManifold.subset_maximalAtlas (chart_mem true k)) hze).congr_of_eventuallyEq
        heq).contMDiffWithinAt

end Bolza.NativeChamberSheetChart

run_cmd do
  for n in [
    ``Bolza.NativeChamberSheetChart.affineHomeomorph,
    ``Bolza.NativeChamberSheetChart.sheetInclusion_openEmbedding,
    ``Bolza.NativeChamberSheetChart.sheet_apply,
    ``Bolza.NativeChamberSheetChart.sheet_symm,
    ``Bolza.NativeChamberSheetChart.sheet_chart_maximal] do
    let info ← Lean.getConstInfo n
    if info.type.hasSorry then Lean.throwError m!"{n}: recovery in TYPE"
    if let some value := info.value? then
      if value.hasSorry then Lean.throwError m!"{n}: recovery in VALUE"

#print axioms Bolza.NativeChamberSheetChart.affineHomeomorph
#print axioms Bolza.NativeChamberSheetChart.sheetInclusion_openEmbedding
#print axioms Bolza.NativeChamberSheetChart.sheet_apply
#print axioms Bolza.NativeChamberSheetChart.sheet_symm
#print axioms Bolza.NativeChamberSheetChart.sheet_chart_maximal
