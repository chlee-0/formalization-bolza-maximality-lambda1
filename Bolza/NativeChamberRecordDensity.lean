/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.NativeChamberFirstSheet
public import Bolza.ThinPartVertexResidualDensity

/-! The native first-sheet density and the regularized record area weight. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.NativeChamberRecordDensity

open Bundle GluedCurve
open scoped ContDiff Manifold UpperHalfPlane

attribute [local instance] T3AxialBaseline.sourcePseudoMetric
  T3AxialBaseline.sourceCharts T3AxialBaseline.sourceManifold

local notation "P" => 𝓘(ℝ, ThinPartFermi.Plane)
local notation "CC" => 𝓘(ℂ, ℂ)
local notation "D" => ThinPartChamberTopology.domain
local notation "planeDomain" => ThinPartRealModel.coordinates '' D
local notation "firstSheet" => ThinPartPromotedSheets.charts NativeChamberFirstSheet.firstInclusion
  NativeChamberFirstSheet.firstInclusion_openEmbedding 0
local notation "point" => ThinPartGnomonicJacobian.point
local notation "ofRealPoint" => ThinPartComplexVertex.ofReal

variable (G : WPNativeBolzaEvaluation.Geometry)

local notation "gR" => LocalMaximalityModelMetric.bundle (gC := G.metric)
local notation "HG" => LocalMaximalityCurveDensityRegularity.cover_isometry
  G.metric G.projection G.localDiffeo G.pullback

/-- The Gram density uses the actual metric and the fixed first-sheet inverse chart. -/
def gramDensity (p : ThinPartFermi.Plane) : ℝ := by
  letI : RiemannianBundle (fun y : Space => TangentSpace P y) := gR
  exact ThinPartSourceChartGram.density (firstSheet).symm p

set_option backward.isDefEq.respectTransparency false in
/-- Every commuting holomorphic branch on this chamber yields the same density. -/
theorem branch_coefficient (H : ℂ → ℍ) (han : ∀ z ∈ D, ContMDiffAt CC CC ω H z)
    (hlift : ∀ p ∈ planeDomain,
      G.projection (ThinPartUniformizingCoefficient.planeLift H p) = (firstSheet).symm p)
    (p : ThinPartFermi.Plane) (hp : p ∈ planeDomain) :
    gramDensity G p = ThinPartUniformizingCoefficient.coefficient H p := by
  letI : RiemannianBundle (fun y : Space => TangentSpace P y) := gR
  have ht : (firstSheet).target = planeDomain :=
    ThinPartPromotedSheets.charts_target NativeChamberFirstSheet.firstInclusion
      NativeChamberFirstSheet.firstInclusion_openEmbedding 0
  have hchart : firstSheet ∈ IsManifold.maximalAtlas P ω Space :=
    ThinPartCoverAtlasCompatibility.promoted_maximal G.projection
      (T3NativeWPCover.complex_localDiffeo G) G.localDiffeo
      (ThinPartCurvatureIntegral.source_surjective G.group G.projection G.quotient G.projection_eq)
      NativeChamberFirstSheet.firstInclusion NativeChamberFirstSheet.firstInclusion_openEmbedding
      0 NativeChamberFirstSheet.first_sheet_chart_maximal
  have hzD (q : ThinPartFermi.Plane) (hq : q ∈ planeDomain) :
      ThinPartRealModel.coordinates.symm q ∈ D := by
    obtain ⟨z, hz, rfl⟩ := hq
    simpa only [ContinuousLinearEquiv.symm_apply_apply] using hz
  have hd (q : ThinPartFermi.Plane) (hq : q ∈ (firstSheet).target) :
      DifferentiableAt ℂ (ThinPartUniformizingCoefficient.ambient H)
        (ThinPartRealModel.coordinates.symm q) := by
    have hqD := hzD q (by rwa [ht] at hq)
    have hh := (UpperHalfPlane.contMDiff_coe (H (ThinPartRealModel.coordinates.symm q))).comp _
      (han _ hqD)
    exact (contMDiffAt_iff_contDiffAt.mp hh).differentiableAt (by simp)
  exact ThinPartUniformizingCoefficient.coefficient_density G.projection G.localDiffeo
    firstSheet H hd (fun q hq => hlift q (by rwa [ht] at hq)) HG hchart p (by rwa [ht])

set_option backward.isDefEq.respectTransparency false in
/-- The D1 pointwise identity on the fixed Gram density supplies the real record
area weight for any branch returned by the native rectangle formulas. -/
theorem area_weight (H : ℂ → ℍ) (han : ∀ z ∈ D, ContMDiffAt CC CC ω H z)
    (hlift : ∀ p ∈ planeDomain,
      G.projection (ThinPartUniformizingCoefficient.planeLift H p) = (firstSheet).symm p)
    (Q : ℂ × ℂ → ℂ) (p : ThinPartFermi.Plane) (hp : p ∈ ThinPartGnomonicChamber.rectangle)
    (hD1 : Q (ofRealPoint p) = (gramDensity G (point p) : ℂ) *
      ThinPartVertexResidualDensity.radius (ofRealPoint p) /
        (ThinPartComplexVertex.height (ofRealPoint p) + 1)) :
    (ThinPartVertexResidualDensity.mass Q (ofRealPoint p)).re =
      ThinPartGnomonicJacobian.jacobian p * ThinPartUniformizingCoefficient.coefficient H (point p) := by
  have hp' : point p ∈ planeDomain :=
    ⟨ThinPartGnomonicChamber.chamberPoint p, ThinPartGnomonicChamber.chamberPoint_bijOn.1 hp, rfl⟩
  rw [branch_coefficient G H han hlift (point p) hp'] at hD1
  have h := ThinPartVertexResidualDensity.mass_real_matching Q
    (ThinPartUniformizingCoefficient.coefficient H) p hp hD1
  simpa only [← Complex.ofReal_mul, Complex.ofReal_re] using congrArg Complex.re h

/-- The common D1 input. The supplied real function is the unregularized
record coefficient in the stereographic metric, expressed at the open
rectangle points. Every record used with this input shares that function. -/
def RecordMetricMatches (recordRhoSq : ThinPartFermi.Plane → ℝ) : Prop :=
  ∀ p ∈ ThinPartGnomonicChamber.rectangle, gramDensity G (point p) = recordRhoSq p

/-- A commuting analytic branch uses the common record coefficient on the
open rectangle. -/
theorem branch_coefficient_eq_record (recordRhoSq : ThinPartFermi.Plane → ℝ)
    (hD1 : RecordMetricMatches G recordRhoSq)
    (H : ℂ → ℍ) (han : ∀ z ∈ D, ContMDiffAt CC CC ω H z)
    (hlift : ∀ p ∈ planeDomain,
      G.projection (ThinPartUniformizingCoefficient.planeLift H p) = (firstSheet).symm p)
    (p : ThinPartFermi.Plane) (hp : p ∈ ThinPartGnomonicChamber.rectangle) :
    ThinPartUniformizingCoefficient.coefficient H (point p) = recordRhoSq p := by
  have hplane : point p ∈ planeDomain :=
    ⟨ThinPartGnomonicChamber.chamberPoint p, ThinPartGnomonicChamber.chamberPoint_bijOn.1 hp, rfl⟩
  exact (branch_coefficient G H han hlift (point p) hplane).symm.trans (hD1 p hp)

end Bolza.NativeChamberRecordDensity

#print axioms Bolza.NativeChamberRecordDensity.gramDensity
#print axioms Bolza.NativeChamberRecordDensity.branch_coefficient
#print axioms Bolza.NativeChamberRecordDensity.area_weight

#print axioms Bolza.NativeChamberRecordDensity.RecordMetricMatches
#print axioms Bolza.NativeChamberRecordDensity.branch_coefficient_eq_record
