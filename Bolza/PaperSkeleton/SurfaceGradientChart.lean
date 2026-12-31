/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.SurfaceTest
import Bolza.PaperSkeleton.YangYau.ComplexAtlasMetric
import Bolza.SpectralTrace.EigenGradientChart

noncomputable section

namespace Bolza.PaperSkeleton.Model.SurfaceGradientChart

open Bundle Set
open scoped Bundle Manifold UpperHalfPlane
open SurfacePatch SurfaceTest YangYau.ComplexAtlasCharts
open SpectralTrace.EigenRegularityCoordinates SpectralTrace.EigenTransportCoordinates
open SpectralTrace.EigenGradientChart (realCoordinates complex_of_realCoordinates)
open ThinPartAmbientCharts (branch)

local notation "P" => 𝓘(ℝ, ThinPartFermi.Plane)

variable (G : Surface)

theorem chart_source (z : ℍ) : (realChart G z).source = source G z := by
  rw [realChart_source, YangYau.ComplexAtlasCharts.chart_source, surfaceBranch_source,
    source_eq_preimage]

theorem chart_apply (z : ℍ) (q : G.carrier) :
    realChart G z q = realCoordinates (chartMap G z q) := by
  change Complex.equivRealProdCLM (YangYau.ComplexAtlasCharts.chart G z q) =
    Complex.equivRealProdCLM (coordinates.symm
      (planePoint (branch G.group G.disjoint z (G.quotient.symm q))))
  rw [YangYau.ComplexAtlasCharts.chart_apply, surfaceBranch_apply, planePoint,
    LinearIsometryEquiv.symm_apply_apply]

theorem chart_target (z : ℍ) : (realChart G z).target = realCoordinates '' sheet G z := by
  ext r
  constructor
  · intro hr
    let q := (realChart G z).symm r
    have hq : q ∈ (realChart G z).source := (realChart G z).map_target hr
    rw [chart_source, source_eq_preimage] at hq
    refine ⟨chartMap G z q, ⟨branch G.group G.disjoint z (G.quotient.symm q),
      (branch G.group G.disjoint z).map_source hq, rfl⟩, ?_⟩
    rw [← chart_apply, (realChart G z).right_inv hr]
  · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    have hq := source_projection_mem G z w hw
    rw [← chart_source] at hq
    simpa only [chart_apply, chartMap_projection G z w hw] using (realChart G z).map_source hq

theorem chart_symm_on_sheet (z : ℍ) {p : Plane} (hp : p ∈ sheet G z) :
    (realChart G z).symm (realCoordinates p) =
      G.projection (UpperHalfPlane.ofComplex (coordinates.symm p)) := by
  obtain ⟨w, hw, rfl⟩ := hp
  have hcoord : halfChart w = coordinates.symm (planePoint w) := by
    rw [halfChart_apply, planePoint, LinearIsometryEquiv.symm_apply_apply]
  have hw' : w ∈ halfChart.source := by simp [halfChart_source]
  rw [realChart_symm_apply, complex_of_realCoordinates, ← hcoord, halfChart.left_inv hw']
  rw [hcoord, planePoint_leftInverse]

/-- The installed metric in the branch coordinates has the hyperbolic height factor. -/
theorem chart_metric (z : ℍ) (p : Plane) (hp : p ∈ sheet G z) (u v : ThinPartFermi.Plane) :
    @inner ℝ (TangentSpace P ((realChart G z).symm (realCoordinates p))) _
      (mfderiv P P (realChart G z).symm (realCoordinates p) u)
      (mfderiv P P (realChart G z).symm (realCoordinates p) v) =
      (u.1 * v.1 + u.2 * v.2) / height p ^ 2 := by
  have htarget : realCoordinates p ∈ (realChart G z).target := by
    rw [chart_target]
    exact ⟨p, hp, rfl⟩
  exact YangYau.ComplexAtlasMetric.installed_metric_in_chart G z (realCoordinates p) htarget u v

end Bolza.PaperSkeleton.Model.SurfaceGradientChart

#print axioms Bolza.PaperSkeleton.Model.SurfaceGradientChart.chart_target
#print axioms Bolza.PaperSkeleton.Model.SurfaceGradientChart.chart_symm_on_sheet
#print axioms Bolza.PaperSkeleton.Model.SurfaceGradientChart.chart_metric
