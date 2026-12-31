/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.SpectralTrace.EigenTransportTest

noncomputable section

namespace Bolza.SpectralTrace.EigenGradientChart

open GluedCurve Set
open scoped UpperHalfPlane
open EigenRegularityCoordinates EigenTransportCoordinates EigenTransportChart EigenTransportTest
open ThinPartAmbientCharts (branch)
open WPNativeBolzaEvaluation (Geometry)

attribute [local instance] T3AxialBaseline.sourcePseudoMetric
  T3AxialBaseline.sourceCharts T3AxialBaseline.sourceManifold

local notation "B" => ThinPartFermi.Plane

/-- The same upper coordinates in the product model of the native source atlas. -/
def realCoordinates : Plane ≃L[ℝ] B :=
  coordinates.symm.toContinuousLinearEquiv.trans Complex.equivRealProdCLM

theorem complex_of_realCoordinates (p : Plane) :
    Complex.equivRealProdCLM.symm (realCoordinates p) = coordinates.symm p := by
  change Complex.equivRealProdCLM.symm (Complex.equivRealProdCLM (coordinates.symm p)) = _
  exact Complex.equivRealProdCLM.symm_apply_apply _

def density (p : Plane) : ℝ := 1 / height p ^ 2

def liftPoint (G : Geometry) (p : Plane) : Space :=
  G.projection (UpperHalfPlane.ofComplex (coordinates.symm p))

def chart (G : Geometry) (z : ℍ) : OpenPartialHomeomorph Space B :=
  ((G.quotient.symm.toOpenPartialHomeomorph.trans (branch G.group G.disjoint z)).trans
    UpperHalfPlane.ofComplex.symm).trans Complex.equivRealProdCLM.toHomeomorph.toOpenPartialHomeomorph

theorem chart_source (G : Geometry) (z : ℍ) : (chart G z).source = source G z := by
  rw [source_eq_preimage]
  simp [chart, OpenPartialHomeomorph.trans_source, UpperHalfPlane.ofComplex]

theorem chart_apply (G : Geometry) (z : ℍ) (q : Space) :
    chart G z q = realCoordinates (chartMap G z q) := by
  change Complex.equivRealProdCLM
      ((branch G.group G.disjoint z (G.quotient.symm q) : ℍ) : ℂ) =
    Complex.equivRealProdCLM (coordinates.symm (planePoint (branch G.group G.disjoint z
      (G.quotient.symm q))))
  simp [planePoint]

theorem chart_symm_apply (G : Geometry) (z : ℍ) (r : B) :
    (chart G z).symm r =
      G.projection (UpperHalfPlane.ofComplex (Complex.equivRealProdCLM.symm r)) := by
  change G.quotient ((branch G.group G.disjoint z).symm
    (UpperHalfPlane.ofComplex (Complex.equivRealProdCLM.symm r))) = _
  rw [ThinPartAmbientCharts.branch_symm, G.projection_eq]

theorem chart_symm (G : Geometry) (z : ℍ) (p : Plane) :
    (chart G z).symm (realCoordinates p) = liftPoint G p := by
  rw [chart_symm_apply, complex_of_realCoordinates] <;> rfl

theorem chart_target (G : Geometry) (z : ℍ) :
    (chart G z).target = realCoordinates '' sheet G z := by
  ext r
  constructor
  · intro hr
    let y := (chart G z).symm r
    have hy := (chart G z).map_target hr
    rw [chart_source, source_eq_preimage] at hy
    refine ⟨chartMap G z y, ⟨branch G.group G.disjoint z (G.quotient.symm y),
      (branch G.group G.disjoint z).map_source hy, rfl⟩, ?_⟩
    rw [← chart_apply, (chart G z).right_inv hr]
  · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    have hy := source_projection_mem G z w hw
    rw [← chart_source] at hy
    simpa only [chart_apply, chartMap_projection G z w hw] using (chart G z).map_source hy

end Bolza.SpectralTrace.EigenGradientChart
