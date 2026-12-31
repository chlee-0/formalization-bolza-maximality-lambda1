/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.Reference
import Bolza.KYBall.FirstEnclosureSector
import Bolza.SpectralTrace.FirstEnclosureJoin
import Bolza.NativeSphereAreaChamber
import Bolza.NativeCellCountAreaBounds

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Bolza.KYBall.AreaNormalizationReference

open GluedCurve MeasureTheory WPNativeBolzaEvaluation

attribute [local instance] T3AxialBaseline.sourcePseudoMetric
  T3AxialBaseline.sourceCharts T3AxialBaseline.sourceManifold

private theorem cell_count_of_lower (G : Geometry) (A : ThinPartAmbientL2.Cover G.group G.disjoint)
    (hS : S_B) (hl : (15 : ℝ) / 4 ≤ BolzaSpectralInput.lambdaB G A) : NativeExactArea.CellCount G :=
  NativeCellCountAreaBounds.cell_count_of_area_upper G hS
    (NativeSphereAreaChamber.atlas_area_lt_six_pi_of_lower G A hl)

private theorem lower_from_baseline (G : Geometry) (A : ThinPartAmbientL2.Cover G.group G.disjoint) :
    (15 : ℝ) / 4 ≤ BolzaSpectralInput.lambdaB G A :=
  (show (15 : ℝ) / 4 ≤ BolzaSpectralInput.lower by
    norm_num [BolzaSpectralInput.lower]).trans (SpectralTrace.FirstEnclosureJoin.first_enclosure G A).1

/-- The native atlas area from the lower bound used in the cell count. -/
theorem atlas_area_four_pi_of_lower (G : Geometry) (A : ThinPartAmbientL2.Cover G.group G.disjoint)
    (hS : S_B) (hl : (15 : ℝ) / 4 ≤ BolzaSpectralInput.lambdaB G A) :
    (LocalMaximalityCurveModelVolume.realAtlasVolume G.metric).real Set.univ = 4 * Real.pi :=
  (NativeExactArea.atlas_area_four_pi_iff G).mpr (cell_count_of_lower G A hS hl)

/-- The native atlas area from the proved first-eigenvalue enclosure. -/
theorem atlas_area_four_pi (G : Geometry) (A : ThinPartAmbientL2.Cover G.group G.disjoint)
    (hS : S_B) : (LocalMaximalityCurveModelVolume.realAtlasVolume G.metric).real Set.univ = 4 * Real.pi :=
  atlas_area_four_pi_of_lower G A hS (lower_from_baseline G A)

/-- Evaluate the native integral on the actual quotient cells from the
lower bound used in the cell count. -/
theorem reference_area_of_lower (G : Geometry) (A : ThinPartAmbientL2.Cover G.group G.disjoint)
    (hS : S_B) (hl : (15 : ℝ) / 4 ≤ BolzaSpectralInput.lambdaB G A) : Reference.ReferenceArea G := by
  letI := LocalMaximalityModelMetric.bundle (gC := G.metric)
  exact (NativeExactArea.integral_one_four_pi_iff G).mpr (cell_count_of_lower G A hS hl)

/-- Evaluate the native integral on the actual quotient cells. -/
theorem reference_area (G : Geometry) (A : ThinPartAmbientL2.Cover G.group G.disjoint)
    (hS : S_B) : Reference.ReferenceArea G :=
  reference_area_of_lower G A hS (lower_from_baseline G A)

end Bolza.KYBall.AreaNormalizationReference

#print axioms Bolza.KYBall.AreaNormalizationReference.atlas_area_four_pi
#print axioms Bolza.KYBall.AreaNormalizationReference.reference_area

set_option pp.fullNames true in
#print axioms Bolza.KYBall.AreaNormalizationReference.atlas_area_four_pi_of_lower
set_option pp.fullNames true in
#print axioms Bolza.KYBall.AreaNormalizationReference.reference_area_of_lower
