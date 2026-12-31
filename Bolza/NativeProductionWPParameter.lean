/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.NativeFamilyDirection
public import Bolza.TraceQuadSlot

@[expose] public section
noncomputable section

namespace Bolza.NativeProductionWPParameter

open WPNativeBolzaEvaluation
open scoped BigOperators

set_option autoImplicit false in
/-- The exact native WP square of the field used by the production member. -/
theorem production_wpNormSq (G : Geometry) (xh yh : Fin 3 → ℝ) (t : ℝ)
    (hu : TraceQuadSlot.sq xh + TraceQuadSlot.sq yh = 1) :
    WPNativeBeltramiField.wpNormSq
      (T3QuadraticDictionary.field G (T3NativeWPUnits.normalizedDirection G
        (t • T3Corrector.DT xh) (t • T3Corrector.DT yh))).val G.metric
      (LocalMaximalityCurveModelVolume.realAtlasVolume G.metric) = t ^ 2 := by
  rw [T3NativeWPUnits.normalized_wpNormSq, NativeFamilyDirection.sum_sq_scaled,
    NativeFamilyDirection.split_sum]
  change t ^ 2 * (TraceQuadSlot.sq xh + TraceQuadSlot.sq yh) = t ^ 2
  rw [hu, mul_one]

set_option autoImplicit false in
/-- The production parameter has native norm `|t|` for either sign of `t`. -/
theorem production_native_norm_abs (hS : S_B) (G : Geometry)
    (xh yh : Fin 3 → ℝ) (t : ℝ)
    (hu : TraceQuadSlot.sq xh + TraceQuadSlot.sq yh = 1) :
    letI := normedGroup hS G
    ‖T3QuadraticDictionary.field G (T3NativeWPUnits.normalizedDirection G
      (t • T3Corrector.DT xh) (t • T3Corrector.DT yh))‖ = |t| := by
  letI := normedGroup hS G
  rw [T3NativeWPUnits.normalized_native_norm, NativeFamilyDirection.sum_sq_scaled,
    NativeFamilyDirection.split_sum]
  change Real.sqrt (t ^ 2 * (TraceQuadSlot.sq xh + TraceQuadSlot.sq yh)) = |t|
  rw [hu, mul_one, Real.sqrt_sq_eq_abs]

set_option autoImplicit false in
/-- For nonnegative production parameters, the native harmonic norm is exactly `t`.
Marked chart coverage and a radius in WP distance require separate arguments. -/
theorem production_native_norm (hS : S_B) (G : Geometry)
    (xh yh : Fin 3 → ℝ) (t : ℝ) (ht : 0 ≤ t)
    (hu : TraceQuadSlot.sq xh + TraceQuadSlot.sq yh = 1) :
    letI := normedGroup hS G
    ‖T3QuadraticDictionary.field G (T3NativeWPUnits.normalizedDirection G
      (t • T3Corrector.DT xh) (t • T3Corrector.DT yh))‖ = t := by
  letI := normedGroup hS G
  rw [production_native_norm_abs hS G xh yh t hu, abs_of_nonneg ht]

end Bolza.NativeProductionWPParameter

#print axioms Bolza.NativeProductionWPParameter.production_wpNormSq
#print axioms Bolza.NativeProductionWPParameter.production_native_norm_abs
#print axioms Bolza.NativeProductionWPParameter.production_native_norm
