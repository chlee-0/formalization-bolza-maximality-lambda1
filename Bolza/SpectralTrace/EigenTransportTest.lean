/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.SpectralTrace.EigenTransportChart

noncomputable section

namespace Bolza.SpectralTrace.EigenTransportTest

open Bundle Function GluedCurve MeasureTheory Set TopologicalSpace
open scoped ContDiff Distributions Manifold UpperHalfPlane
open EigenRegularityCoordinates EigenTransportCoordinates EigenTransportChart EigenRegularityNative
open ThinPartAmbientCharts (branch)

attribute [local instance] T3AxialBaseline.sourcePseudoMetric
  T3AxialBaseline.sourceCharts T3AxialBaseline.sourceManifold

local notation "P" => 𝓘(ℝ, ThinPartFermi.Plane)
local notation "E" => 𝓘(ℝ, Plane)
local notation "C" => 𝓘(ℝ, ℂ)

variable (G : WPNativeBolzaEvaluation.Geometry)

def chartMap (z : ℍ) (q : Space) : Plane :=
  planePoint (branch G.group G.disjoint z (G.quotient.symm q))

theorem source_projection_mem (z w : ℍ) (hw : w ∈ (branch G.group G.disjoint z).target) :
    G.projection w ∈ source G z := by
  have h := (branch G.group G.disjoint z).map_target hw
  rw [ThinPartAmbientCharts.branch_symm] at h
  exact ⟨ThinPartEmbeddedCollar.ambientProjection G.group w, h, G.projection_eq w⟩

theorem chartMap_projection (z w : ℍ) (hw : w ∈ (branch G.group G.disjoint z).target) :
    chartMap G z (G.projection w) = planePoint w := by
  unfold chartMap
  rw [← G.projection_eq, G.quotient.symm_apply_apply,
    ← ThinPartAmbientCharts.branch_symm G.group G.disjoint z,
    (branch G.group G.disjoint z).right_inv hw]

theorem chartMap_analytic (z : ℍ) {q : Space} (hq : q ∈ source G z) :
    ContMDiffAt P E ω (chartMap G z) q := by
  letI := ThinPartAmbientCharts.chartedSpace G.group G.disjoint
  letI := ThinPartAmbientCharts.analytic_manifold G.group G.disjoint
    (ThinPartIsometryAnalytic.groups_analytic G.group)
  rw [source_eq_preimage] at hq
  have hb := ThinPartAmbientCharts.branch_analytic G.group G.disjoint
    (ThinPartIsometryAnalytic.groups_analytic G.group) z (G.quotient.symm q) hq
  have hq' := ThinPartSmoothSource.inverse_analytic G.group G.disjoint G.projection
    G.quotient G.projection_eq G.localDiffeo q
  have hp : ContMDiff C E ω planePoint :=
    (coordinates.toContinuousLinearEquiv.contDiff.contMDiff :
      ContMDiff C E ω coordinates).comp ThinPartFermiCovering.coe_analytic
  exact (hp _).comp q (hb.comp q hq')

/-- A compact coordinate test descends on the chosen source chart and is
extended by zero off that chart. -/
def sourceTest (z : ℍ) (φ : Plane → ℝ) : Space → ℝ :=
  (source G z).indicator (φ ∘ chartMap G z)

theorem sourceTest_pull (z : ℍ) (φ : Plane → ℝ) :
    EqOn (coordinateLift (fun w => sourceTest G z φ (G.projection w))) φ (sheet G z) := by
  rintro _ ⟨w, hw, rfl⟩
  change sourceTest G z φ (G.projection (UpperHalfPlane.ofComplex
    (coordinates.symm (planePoint w)))) = φ (planePoint w)
  rw [planePoint_leftInverse w, sourceTest, indicator_of_mem (source_projection_mem G z w hw),
    Function.comp_apply, chartMap_projection G z w hw]

/-- The closed support of the zero extension stays in the source chart. -/
theorem sourceTest_tsupport (z : ℍ) {φ : Plane → ℝ} (hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ sheet G z) : tsupport (sourceTest G z φ) ⊆ source G z := by
  let F : Plane → Space := G.projection ∘ UpperHalfPlane.ofComplex ∘ coordinates.symm
  have hcont : ContinuousOn F (tsupport φ) := by
    apply G.localDiffeo.contMDiff.continuous.comp_continuousOn
    apply UpperHalfPlane.ofComplex.continuousOn.comp
      coordinates.symm.continuous.continuousOn
    intro p hp
    have h := sheet_subset_upper G z (hs hp)
    change 0 < (coordinates.symm p).im at h
    exact UpperHalfPlane.ofComplex.map_target (mem_univ (⟨coordinates.symm p, h⟩ : ℍ))
  letI sourceHausdorff : T2Space Space := CurveAtlas.topology_model.2.1
  have hclosed := (hc.image_of_continuousOn hcont).isClosed
  have hsupp : support (sourceTest G z φ) ⊆ F '' tsupport φ := by
    intro q hq
    have hq' : q ∈ source G z := by
      by_contra hnot
      exact hq (indicator_of_notMem hnot _)
    have hp : chartMap G z q ∈ tsupport φ := by
      apply subset_closure
      intro he
      apply hq
      rw [sourceTest, indicator_of_mem hq', Function.comp_apply, he]
    refine ⟨chartMap G z q, hp, ?_⟩
    rw [source_eq_preimage] at hq'
    let w := branch G.group G.disjoint z (G.quotient.symm q)
    change G.projection (UpperHalfPlane.ofComplex (coordinates.symm (planePoint w))) = q
    rw [planePoint_leftInverse w, ← G.projection_eq]
    change G.quotient (ThinPartEmbeddedCollar.ambientProjection G.group
      (branch G.group G.disjoint z (G.quotient.symm q))) = q
    rw [ThinPartAmbientCharts.branch_section G.group G.disjoint z _ hq',
      G.quotient.apply_symm_apply]
  apply (closure_minimal hsupp hclosed).trans
  rintro _ ⟨p, hp, rfl⟩
  obtain ⟨w, hw, rfl⟩ := hs hp
  change G.projection (UpperHalfPlane.ofComplex (coordinates.symm (planePoint w))) ∈ source G z
  rw [planePoint_leftInverse w]
  exact source_projection_mem G z w hw

theorem sourceTest_smooth (z : ℍ) {φ : Plane → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ sheet G z) :
    ContMDiff P 𝓘(ℝ, ℝ) ∞ (sourceTest G z φ) := by
  intro q
  by_cases hq : q ∈ source G z
  · have hchart : ContMDiffAt P E ∞ (chartMap G z) q :=
      (chartMap_analytic G z hq).of_le (by simp)
    apply ((hφ.contMDiff _).comp q hchart).congr_of_eventuallyEq
    filter_upwards [(source_open G z).mem_nhds hq] with y hy
    exact indicator_of_mem hy _
  · apply (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    exact notMem_tsupport_iff_eventuallyEq.mp (fun h => hq (sourceTest_tsupport G z hc hs h))

end Bolza.SpectralTrace.EigenTransportTest
