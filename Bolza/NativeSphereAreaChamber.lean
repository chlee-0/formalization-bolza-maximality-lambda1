/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.NativeSphereAreaUpper
public import Bolza.NativeSphereChamberEnergy

/-! The chamber energy bound gives a strict upper bound for native Bolza area. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.NativeSphereAreaChamber

open MeasureTheory Set
open scoped BigOperators

variable (G : WPNativeBolzaEvaluation.Geometry)

local notation "atlas" => LocalMaximalityCurveModelVolume.realAtlasVolume G.metric

/-- The actual first value and the coarse chamber energy bound put native area
below the upper endpoint of the cell-count interval. -/
theorem atlas_area_lt_six_pi_of_lower (A : ThinPartAmbientL2.Cover G.group G.disjoint)
    (hLambda : (15 : ℝ) / 4 ≤ BolzaSpectralInput.lambdaB G A) :
    (atlas).real univ < 6 * Real.pi := by
  have hEnergy : (∑ i : Fin 3, NativeSphereAreaUpper.coordinateEnergy G i) ≤
      (200 : ℝ) / 3 := by
    simpa only [NativeSphereAreaUpper.coordinateEnergy] using
      NativeSphereChamberEnergy.coordinate_dirichlet_sum_le G A
  have hRayleigh := (NativeSphereAreaUpper.lambda_mul_area_le_coordinate_energy G A).trans
    hEnergy
  apply lt_of_not_ge
  intro hArea
  have hCap : (15 : ℝ) / 4 * (6 * Real.pi) ≤ (200 : ℝ) / 3 :=
    (mul_le_mul_of_nonneg_left hArea (by norm_num)).trans
      ((mul_le_mul_of_nonneg_right hLambda ENNReal.toReal_nonneg).trans hRayleigh)
  linarith only [hCap, Real.pi_gt_three]

end Bolza.NativeSphereAreaChamber

#print axioms Bolza.NativeSphereAreaChamber.atlas_area_lt_six_pi_of_lower
