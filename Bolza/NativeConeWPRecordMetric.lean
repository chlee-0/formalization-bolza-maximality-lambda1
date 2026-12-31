/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.NativeChamberRecordDensity
public import Bolza.NativeConeMeanGraphTrace
public import Bolza.NativeConeWPRecordPoint
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! The graph and first-sheet WP formulas use the same area coefficient. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.NativeConeWPRecordMetric

open Bundle CurveAtlas Filter GluedCurve Topology
open scoped ContDiff InnerProductSpace Manifold

attribute [local instance] T3AxialBaseline.sourcePseudoMetric
  T3AxialBaseline.sourceCharts T3AxialBaseline.sourceManifold

local notation "Plane" => ThinPartFermi.Plane
local notation "P" => 𝓘(ℝ, Plane)
local notation "Φ" => ThinPartRealModel.coordinates
local notation "rect" => ThinPartGnomonicChamber.rectangle
local notation "point" => ThinPartGnomonicJacobian.point
local notation "zAt" => ThinPartGnomonicChamber.chamberPoint
local notation "firstSheet" => ThinPartPromotedSheets.charts NativeChamberFirstSheet.firstInclusion
  NativeChamberFirstSheet.firstInclusion_openEmbedding 0
local notation "firstComplex" => ThinPartHolomorphicSheets.complexCharts
  NativeChamberFirstSheet.firstInclusion NativeChamberFirstSheet.firstInclusion_openEmbedding 0

set_option backward.isDefEq.respectTransparency false in
/-- The first-sheet inverse has the same germ as the graph inverse centered
at the point above the record rectangle. -/
theorem inverse_germ (p : Plane) (hp : p ∈ rect) :
    ((firstSheet).symm : Plane → Space) =ᶠ[𝓝 (point p)]
      (NativeChamberWalls.graphChart (NativeConeWPRecordPoint.center p hp)).symm := by
  let z := zAt p
  let a := NativeConeWPRecordPoint.center p hp
  let k : Kind := .graph a.1 a.2
  have hzD := ThinPartGnomonicChamber.chamberPoint_bijOn.1 hp
  have ha : a.1.val = (z, ThinPartChamberSheets.value false z) :=
    ThinPartChamberSheets.parameter_val false z hzD
  have ha1 : a.1.val.1 = z := congrArg Prod.fst ha
  have ha2 : a.1.val.2 = ThinPartChamberSheets.value false z := congrArg Prod.snd ha
  have hz : z ∈ UnbranchedChart.baseDomain a.1.val.2 := by
    have h := UnbranchedChart.center_in_domain a.1.val.1 a.1.val.2 a.1.property a.2
    rwa [ha1] at h
  have hroot : UnbranchedChart.unitRoot a.1.val.2 z = 1 := by
    have h := UnbranchedChart.unitRoot_center a.1.val.1 a.1.val.2 a.1.property a.2
    rwa [ha1] at h
  have hcont : ContinuousAt (fun w => ThinPartChamberSheets.value false w +
      a.1.val.2 * UnbranchedChart.unitRoot a.1.val.2 w) z :=
    (ThinPartChamberSheets.value_analytic false z hzD).continuousAt.add
      (continuousAt_const.mul (UnbranchedChart.analytic_unitRoot _ z hz).continuousAt)
  have hne : ThinPartChamberSheets.value false z +
      a.1.val.2 * UnbranchedChart.unitRoot a.1.val.2 z ≠ 0 := by
    rw [hroot, mul_one, ha2, ← two_mul]
    exact mul_ne_zero two_ne_zero (ThinPartChamberSheets.value_nonzero false z)
  have he : ((firstComplex).symm : ℂ → Space) =ᶠ[𝓝 z] (chart false k).symm := by
    filter_upwards [ThinPartChamberTopology.domain_open.mem_nhds hzD,
      (UnbranchedChart.base_open _).mem_nhds hz,
      hcont.eventually (isOpen_compl_singleton.mem_nhds hne)] with w hwD hwB hwne
    rw [NativeChamberFirstSheet.first_sheet_symm, chart_inverse false k w hwB]
    change inclusion false
      (NativeChamberSheetChart.toCurve (ThinPartChamberSheets.parameter false w)) = _
    congr 1
    apply Subtype.ext
    change (ThinPartChamberSheets.parameter false w).val =
      UnbranchedChart.parametrization a.1.val.2 w
    rw [ThinPartChamberSheets.parameter_val false w hwD]
    exact (UnbranchedChart.parameter_coordinate a.1.val.2 a.2
      (w, ThinPartChamberSheets.value false w)
      ⟨ThinPartChamberSheets.value_square false w hwD, hwB, hwne⟩).symm
  have hm : Tendsto (Φ).symm (𝓝 (point p)) (𝓝 z) := by
    have hc : ContinuousAt (Φ).symm (point p) := (Φ).symm.continuous.continuousAt
    simpa only [ThinPartGnomonicJacobian.point, ContinuousLinearEquiv.symm_apply_apply] using
      hc.tendsto
  filter_upwards [he.comp_tendsto hm] with w hw
  rw [ThinPartPromotedSheets.charts_inverse]
  exact (NativeChamberFirstSheet.first_sheet_symm ((Φ).symm w)).symm.trans hw

set_option backward.isDefEq.respectTransparency false in
/-- The conformal coefficient used by the pointwise WP kernel is the same
first-sheet Gram density as in the mass record. -/
theorem coefficient_eq_gram (G : WPNativeBolzaEvaluation.Geometry)
    (p : Plane) (hp : p ∈ rect) :
    NativeConeWPRecordPoint.metricCoefficient G p hp =
      NativeChamberRecordDensity.gramDensity G (point p) := by
  letI : RiemannianBundle (fun y : Space => TangentSpace P y) :=
    LocalMaximalityModelMetric.bundle (gC := G.metric)
  let a := NativeConeWPRecordPoint.center p hp
  let k : Kind := .graph a.1 a.2
  let z := zAt p
  let c := chart false k
  let d := NativeConeWPRecordPoint.metricCoefficient G p hp
  have ha : a.1.val.1 = z :=
    congrArg Prod.fst (ThinPartChamberSheets.parameter_val false z
      (ThinPartGnomonicChamber.chamberPoint_bijOn.1 hp))
  have hlocus : a.1 ∈ locus k := (UnbranchedChart.center_mem _ _ a.1.property a.2).2
  have hzEq : c (inclusion false a.1) = z := by
    change chart false k (inclusion false a.1) = z
    rw [chart_apply]
    exact (affine_at k ⟨a.1, hlocus⟩).trans ha
  have hsrc : inclusion false a.1 ∈ c.source := NativeConeWPRecordPoint.center_mem p hp
  have hz : z ∈ c.target := hzEq ▸ c.map_source hsrc
  have hpoint : c.symm z = inclusion false a.1 := hzEq ▸ c.left_inv hsrc
  have hd : 0 < d := G.positive false k ⟨inclusion false a.1, hsrc⟩
  have hcoeff : G.rho false k ⟨c.symm z, c.map_target hz⟩ = d := by
    change G.rho false k ⟨c.symm z, c.map_target hz⟩ =
      G.rho false k ⟨inclusion false a.1, hsrc⟩
    exact congrArg (G.rho false k) (Subtype.ext hpoint)
  have hmetric (u v : Plane) :
      inner ℝ (mfderiv P P (NativeChamberWalls.graphChart a).symm (point p) u)
        (mfderiv P P (NativeChamberWalls.graphChart a).symm (point p) v) =
        d * (u.1 * v.1 + u.2 * v.2) := by
    have h := NativeConeMeanGraphTrace.graph_metric G a z hz u v
    change _ = G.rho false k ⟨c.symm z, c.map_target hz⟩ * _ at h
    exact h.trans (congrArg (fun r => r * (u.1 * v.1 + u.2 * v.2)) hcoeff)
  have he := inverse_germ p hp
  have hder := he.mfderiv_eq (I := P) (I' := P)
  have hval := he.self_of_nhds
  have hgram (i j : Fin 2) :
      ThinPartSourceChartGram.gram (firstSheet).symm (point p) i j =
      if i = j then d else 0 := by
    unfold ThinPartSourceChartGram.gram
    rw [hder, hval]
    change inner ℝ
      (mfderiv P P (NativeChamberWalls.graphChart a).symm (point p)
        (ThinPartFermiMetricVolume.coordinateVector i))
      (mfderiv P P (NativeChamberWalls.graphChart a).symm (point p)
        (ThinPartFermiMetricVolume.coordinateVector j)) = _
    rw [hmetric]
    fin_cases i <;> fin_cases j <;>
      simp [ThinPartFermiMetricVolume.coordinateVector]
  change d = ThinPartSourceChartGram.density (firstSheet).symm (point p)
  rw [ThinPartSourceChartGram.density, Matrix.det_fin_two, hgram 0 0, hgram 1 1,
    hgram 0 1, hgram 1 0]
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  simp only [if_pos rfl, if_true, if_neg h01, if_neg h01.symm, mul_zero, sub_zero]
  rw [← pow_two, Real.sqrt_sq_eq_abs, abs_of_pos hd]

end Bolza.NativeConeWPRecordMetric

#print axioms Bolza.NativeConeWPRecordMetric.inverse_germ
#print axioms Bolza.NativeConeWPRecordMetric.coefficient_eq_gram
