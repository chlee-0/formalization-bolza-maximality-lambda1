/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.HarmonicBasis

noncomputable section

namespace Bolza.KYBall.HarmonicDirection

open Complex GluedCurve CurveAtlas WPNativeBolzaEvaluation
open HarmonicBasis

/-- Native field of the KY tangent `μ_x + i μ_y`. -/
def direction (G : Geometry) (x y : Fin 3 → ℝ) : WPNativeBeltramiComplex.fields G.rho :=
  T3QuadraticDictionary.field G (T3NativeWPUnits.normalizedDirection G x y)

private theorem local_direction (G : Geometry) (x y : Fin 3 → ℝ)
    (side : Bool) (k : Kind) (p : FrameRegularity.Patch side k) :
    T3QuadraticDictionary.mu G (T3NativeWPUnits.normalizedDirection G x y) side k p =
      ∑ j : Fin 3, ((x j : ℂ) + I * (y j : ℂ)) *
        T3QuadraticDictionary.mu G (coordinates G j) side k p := by
  rw [T3QuadraticDictionary.mu_expansion]
  apply Finset.sum_congr rfl
  intro j _
  rw [local_axis]
  simp only [T3NativeWPUnits.normalizedDirection, T3QuadraticDictionary.direction, scale,
    Complex.ofReal_inv]
  ring

/-- The selected coefficients are exactly the real and imaginary axis combinations used in KY. -/
theorem selected_direction (G : Geometry) (x y : Fin 3 → ℝ) (p : Space) :
    BeltramiEnergy.selected MeasurableFrame.canonicalCover
      (WPNativeBeltramiField.coefficients (direction G x y).val) p =
      directionCoefficient G x p + I * directionCoefficient G y p := by
  let C := MeasurableFrame.canonicalCover
  obtain ⟨l, hl⟩ := C.mem_cell p
  have haxis (j : Fin 3) : selected G j p =
      T3QuadraticDictionary.mu G (coordinates G j) (C.side l) (C.kind l)
        (C.cellLift l ⟨p, hl⟩) :=
    BeltramiEnergy.selected_of_mem C (T3QuadraticDictionary.mu G (coordinates G j)) hl
  unfold direction
  rw [T3QuadraticDictionary.field_coefficients, BeltramiEnergy.selected_of_mem C _ hl,
    local_direction]
  simp only [directionCoefficient, haxis, add_mul,
    Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]

/-- KY's `t²` is the native WP tangent norm squared in these real coordinates. -/
theorem direction_wpNormSq (G : Geometry) (x y : Fin 3 → ℝ) :
    WPNativeBeltramiField.wpNormSq (direction G x y).val G.metric
      (LocalMaximalityCurveModelVolume.realAtlasVolume G.metric) =
      ∑ j : Fin 3, ((x j) ^ 2 + (y j) ^ 2) :=
  T3NativeWPUnits.normalized_wpNormSq G x y

end Bolza.KYBall.HarmonicDirection
