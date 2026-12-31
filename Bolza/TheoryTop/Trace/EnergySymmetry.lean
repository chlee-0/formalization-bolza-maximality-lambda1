/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.NativeEnergyExpansion
import Bolza.InverseMetric

/-! Symmetry of the native raw energy density. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace Bolza.TheoryTop.Trace.Energy

open Bundle GluedCurve
open scoped Manifold

attribute [local instance] T3AxialBaseline.sourcePseudoMetric
  T3AxialBaseline.sourceCharts T3AxialBaseline.sourceManifold

local notation "PlaneModel" => 𝓘(ℝ, ThinPartFermi.Plane)
variable (G : WPNativeBolzaEvaluation.Geometry)
variable (A : ThinPartAmbientL2.Cover G.group G.disjoint)
local notation "gR" => LocalMaximalityModelMetric.bundle (gC := G.metric)
local notation "HG" => LocalMaximalityCurveDensityRegularity.cover_isometry
  G.metric G.projection G.localDiffeo G.pullback
local notation "H" => ThinPartSourceH1.ScalarH1 G.group G.disjoint G.projection G.quotient
  G.projection_eq G.localDiffeo HG A
local notation "NG" => ThinPartSourceH1.scalarNormedGroup G.group G.disjoint G.projection G.quotient
  G.projection_eq G.localDiffeo HG A
local notation "NS" => ThinPartSourceH1.scalarNormedSpace G.group G.disjoint G.projection G.quotient
  G.projection_eq G.localDiffeo HG A

/-- The raw energy density pairing is symmetric. -/
theorem kraw_symm (x y : Fin 3 → ℝ) :
    letI : RiemannianBundle (fun p : Space => TangentSpace PlaneModel p) := gR
    letI : NormedAddCommGroup H := NG
    letI : NormedSpace ℝ H := NS
    ∀ (u v : H) (p : Space),
      NativeEnergyExpansion.kraw G A x y u v p = NativeEnergyExpansion.kraw G A x y v u p := by
  letI : RiemannianBundle (fun p : Space => TangentSpace PlaneModel p) := gR
  letI : NormedAddCommGroup H := NG
  letI : NormedSpace ℝ H := NS
  intro u v p
  obtain ⟨i, k, hp⟩ := CurveAtlas.cover p
  have hsym : ∀ a b : TangentSpace 𝓘(ℝ, ℂ) p,
      FrameChange.assembledMetric MeasurableFrame.canonicalCover G.rho p a b =
        FrameChange.assembledMetric MeasurableFrame.canonicalCover G.rho p b a := by
    intro a b
    rw [FrameChange.assembledMetric_in_chart MeasurableFrame.canonicalCover G.rho G.compatible
      i k p hp]
    exact LocalConformalFrame.metric_symmetric i k p hp _ a b
  unfold NativeEnergyExpansion.kraw
  beta_reduce
  rw [InverseMetric.actual_selfadjoint
    (T3QuadraticDictionary.mu G (T3NativeWPUnits.normalizedDirection G x y))
    (T3QuadraticDictionary.mu_compatible G (T3NativeWPUnits.normalizedDirection G x y))
    MeasurableFrame.canonicalCover G.rho G.compatible p]
  exact hsym _ _

end Bolza.TheoryTop.Trace.Energy

#print axioms Bolza.TheoryTop.Trace.Energy.kraw_symm
