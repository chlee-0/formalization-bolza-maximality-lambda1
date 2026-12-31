/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.T3NativeWPGram
public import Bolza.T3QuadraticDictionary

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
namespace Bolza.T3NativeWPUnits
open Complex Set Topology Bundle MeasureTheory
open scoped ComplexConjugate ENNReal
open GluedCurve WPNativeBolzaEvaluation

/-- The exact common native integral, not a numerical WP scale. -/
def weight (G : Geometry) : ℝ :=
  SourceHermitian.weight MeasurableFrame.canonicalCover G.rho
    (LocalMaximalityCurveModelVolume.realAtlasVolume G.metric)

theorem scale_pos (G : Geometry) : 0<Real.sqrt (weight G) := by
  exact Real.sqrt_pos.mpr (T3NativeWPGram.weight_positive G)

/-- The source coefficient form uses conjugated coordinates, while the actual
Beltrami family is linear in z. Both use the independently defined native volume. -/
theorem wpNormSq_formula (G : Geometry) (z : Fin 3 → ℂ) :
    WPNativeBeltramiField.wpNormSq (T3QuadraticDictionary.field G z).val G.metric
      (LocalMaximalityCurveModelVolume.realAtlasVolume G.metric)=
      weight G * ∑ n : Fin 3,‖z n‖^2 := by
  letI := T3NativeWPMeasure.finite_native_volume G
  have h := SourceHermitian.coefficientForm_diagonal MeasurableFrame.canonicalCover
    G.rho G.compatible (T3NativeWPGram.rho_continuous G) G.positive
    (LocalMaximalityCurveModelVolume.realAtlasVolume G.metric)
    (T3NativeWPDensity.density_invariant G) (T3NativeWPGenerators.native_measurePreserving G)
    (T3QuadraticDictionary.quadraticCoordinates z)
  rw [QuadraticGram.coefficientForm_diag] at h
  rw [T3QuadraticDictionary.wpNormSq]
  simpa only [LocalMaximalityWPNorm.wpNormSq,QuadraticNorm.pointNorm,
    T3QuadraticDictionary.mu,T3QuadraticDictionary.quadraticCoordinates,
    Complex.norm_conj,weight] using h

/-- F003's native norm keeps the same explicit S_B assumption. -/
theorem native_norm_formula (hS : S_B) (G : Geometry) (z : Fin 3 → ℂ) :
    letI := normedGroup hS G
    ‖T3QuadraticDictionary.field G z‖=
      Real.sqrt (weight G * ∑ n : Fin 3,‖z n‖^2) := by
  letI := normedGroup hS G
  rw [WPNativeBolzaEvaluation.native_norm hS G,wpNormSq_formula]

/-- The established DT occurs once in each real triple and preserves the
explicit Euclidean six-coordinate square. This is not the native Pi sup norm. -/
theorem direction_square (x y : Fin 3 → ℝ) :
    (∑ n : Fin 3,‖T3QuadraticDictionary.direction x y n‖^2)=
      ∑ n : Fin 3,((x n)^2+(y n)^2) := by
  apply Finset.sum_congr rfl
  intro n _
  fin_cases n <;> simp [T3QuadraticDictionary.direction,T3Corrector.dt,
    Complex.sq_norm,Complex.normSq_apply] <;> ring

/-- The source's linear Beltrami direction, with one DT and a single positive
common native scale. No extra trial mass or numerical W is inserted. -/
def normalizedDirection (G : Geometry) (x y : Fin 3 → ℝ) : Fin 3 → ℂ :=
  fun n => (Real.sqrt (weight G) : ℂ)⁻¹*T3QuadraticDictionary.direction x y n

theorem normalized_wpNormSq (G : Geometry) (x y : Fin 3 → ℝ) :
    WPNativeBeltramiField.wpNormSq
      (T3QuadraticDictionary.field G (normalizedDirection G x y)).val G.metric
      (LocalMaximalityCurveModelVolume.realAtlasVolume G.metric)=
      ∑ n : Fin 3,((x n)^2+(y n)^2) := by
  rw [wpNormSq_formula]
  have hs := scale_pos G
  have hw : 0<weight G := T3NativeWPGram.weight_positive G
  simp only [normalizedDirection,norm_mul,norm_inv,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos hs,mul_pow]
  rw [← Finset.mul_sum,← mul_assoc,inv_pow,Real.sq_sqrt hw.le,
    mul_inv_cancel₀ hw.ne',one_mul,direction_square]

theorem normalized_native_norm (hS : S_B) (G : Geometry) (x y : Fin 3 → ℝ) :
    letI := normedGroup hS G
    ‖T3QuadraticDictionary.field G (normalizedDirection G x y)‖=
      Real.sqrt (∑ n : Fin 3,((x n)^2+(y n)^2)) := by
  letI := normedGroup hS G
  rw [WPNativeBolzaEvaluation.native_norm hS G,normalized_wpNormSq]

theorem normalized_native_unit (hS : S_B) (G : Geometry) (x y : Fin 3 → ℝ)
    (hunit : (∑ n : Fin 3,((x n)^2+(y n)^2))=1) :
    letI := normedGroup hS G
    ‖T3QuadraticDictionary.field G (normalizedDirection G x y)‖=1 := by
  letI := normedGroup hS G
  rw [normalized_native_norm hS G,hunit,Real.sqrt_one]

end Bolza.T3NativeWPUnits

run_cmd do
  for n in [
    ``Bolza.T3NativeWPUnits.weight,
    ``Bolza.T3NativeWPUnits.scale_pos,
    ``Bolza.T3NativeWPUnits.wpNormSq_formula,
    ``Bolza.T3NativeWPUnits.native_norm_formula,
    ``Bolza.T3NativeWPUnits.direction_square,
    ``Bolza.T3NativeWPUnits.normalizedDirection,
    ``Bolza.T3NativeWPUnits.normalized_wpNormSq,
    ``Bolza.T3NativeWPUnits.normalized_native_norm,
    ``Bolza.T3NativeWPUnits.normalized_native_unit] do
    let info ← Lean.getConstInfo n
    if info.type.hasSorry then Lean.throwError m!"{n}: recovery in TYPE"
    if let some value := info.value? then
      if value.hasSorry then Lean.throwError m!"{n}: recovery in VALUE"

set_option pp.proofs true in
#print Bolza.T3NativeWPUnits.weight
#print axioms Bolza.T3NativeWPUnits.weight
set_option pp.proofs true in
#print Bolza.T3NativeWPUnits.scale_pos
#print axioms Bolza.T3NativeWPUnits.scale_pos
set_option pp.proofs true in
#print Bolza.T3NativeWPUnits.wpNormSq_formula
#print axioms Bolza.T3NativeWPUnits.wpNormSq_formula
set_option pp.proofs true in
#print Bolza.T3NativeWPUnits.native_norm_formula
#print axioms Bolza.T3NativeWPUnits.native_norm_formula
set_option pp.proofs true in
#print Bolza.T3NativeWPUnits.direction_square
#print axioms Bolza.T3NativeWPUnits.direction_square
set_option pp.proofs true in
#print Bolza.T3NativeWPUnits.normalizedDirection
#print axioms Bolza.T3NativeWPUnits.normalizedDirection
set_option pp.proofs true in
#print Bolza.T3NativeWPUnits.normalized_wpNormSq
#print axioms Bolza.T3NativeWPUnits.normalized_wpNormSq
set_option pp.proofs true in
#print Bolza.T3NativeWPUnits.normalized_native_norm
#print axioms Bolza.T3NativeWPUnits.normalized_native_norm
set_option pp.proofs true in
#print Bolza.T3NativeWPUnits.normalized_native_unit
#print axioms Bolza.T3NativeWPUnits.normalized_native_unit
