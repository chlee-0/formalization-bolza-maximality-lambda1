/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.T3NativeJoinedEnergyDiagonal

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option diagnostics true
set_option Elab.async false
set_option maxRecDepth 32768
set_option backward.isDefEq.respectTransparency false
namespace Bolza.T3NativeAnalyticInputsBoundEq
open Set Filter MeasureTheory
open GluedCurve WPNativeBolzaEvaluation
open scoped ENNReal


/-- Symbolic native coefficient bound. No numerical WP radius is inserted. -/
def bound (x y : Fin 3 → ℝ) : ℝ :=
  LocalMaximalityWPNorm.evaluationConstant systole *
    Real.sqrt (∑ n : Fin 3, ((x n)^2+(y n)^2))

theorem bound_nonneg (x y : Fin 3 → ℝ) : 0 ≤ bound x y := by
  unfold bound LocalMaximalityWPNorm.evaluationConstant
  exact mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

/-- Measurability uses the actual harmonic dictionary and positive native rho. -/
theorem measurable (G : Geometry) (x y : Fin 3 → ℝ) :
    Measurable (T3NativeFullEnergy.nativeMu G x y) := by
  exact WPHarmonicTensorAdmission.selected_measurable
    (T3QuadraticDictionary.mu G (T3NativeWPUnits.normalizedDirection G x y)) G.rho
    MeasurableFrame.canonicalCover G.compatible
    (T3QuadraticDictionary.mu_compatible G (T3NativeWPUnits.normalizedDirection G x y))
    (T3QuadraticDictionary.mu_harmonic G (T3NativeWPUnits.normalizedDirection G x y))
    G.positive G.measurable

/-- EVERY-witness S_B remains explicit. Boundedness precedes the real supremum. -/
theorem pointwise_bound (hS : S_B) (G : Geometry) (x y : Fin 3 → ℝ) (p : Space) :
    ‖T3NativeFullEnergy.nativeMu G x y p‖ ≤ bound x y := by
  letI := normedGroup hS G
  letI := normedSpace hS G
  let z := T3NativeWPUnits.normalizedDirection G x y
  let F := T3QuadraticDictionary.field G z
  have hpoint (q : Space) : WPNativeBeltramiField.pointNorm F.val G.metric q =
      ‖T3NativeFullEnergy.nativeMu G x y q‖ := by
    rw [WPNativeBeltramiField.pointNorm_eq F.val F.property.1
      MeasurableFrame.canonicalCover G.rho G.compatible G.metric G.assembled]
    exact congrArg (fun M => ‖BeltramiEnergy.selected MeasurableFrame.canonicalCover M q‖)
      (T3QuadraticDictionary.field_coefficients G z)
  obtain ⟨b,_,hb⟩ := WPHarmonicBoundedness.family_bound
    MeasurableFrame.canonicalCover G.rho G.compatible G.positive G.metric G.assembled
    G.group G.disjoint G.analytic G.projection G.quotient G.projection_eq
    G.localDiffeo G.pullback systole systole_pos (c1_systole_lower hS G)
    (T3QuadraticDictionary.mu G z) (T3QuadraticDictionary.mu_compatible G z)
    (T3QuadraticDictionary.mu_harmonic G z)
  have hbounded : BddAbove (Set.range (fun q => WPNativeBeltramiField.pointNorm F.val G.metric q)) := by
    refine ⟨b,?_⟩
    rintro r ⟨q,rfl⟩
    exact (hpoint q).trans_le (hb q)
  calc
    ‖T3NativeFullEnergy.nativeMu G x y p‖ =
        WPNativeBeltramiField.pointNorm F.val G.metric p := (hpoint p).symm
    _ ≤ ⨆ q, WPNativeBeltramiField.pointNorm F.val G.metric q := le_ciSup hbounded p
    _ ≤ LocalMaximalityWPNorm.evaluationConstant systole * ‖F‖ :=
      WPNativeBolzaEvaluation.native_sup_bound hS G F
    _ = bound x y := congrArg
      (fun r : ℝ => LocalMaximalityWPNorm.evaluationConstant systole * r)
      (T3NativeWPUnits.normalized_native_norm hS G x y)

/-- Derived analytic inputs for the accepted SAME-F/D energy theorem, for any
measure and hence its literal sourceVolume. Physical cover and hhol are not in this file. -/
theorem small_inputs (hS : S_B) (G : Geometry) (x y : Fin 3 → ℝ)
    (hsmall : bound x y < 1) (vol : Measure Space) :
    0 ≤ bound x y ∧ bound x y < 1 ∧
    (∀ p, ‖T3NativeFullEnergy.nativeMu G x y p‖ < 1) ∧
    AEStronglyMeasurable (T3NativeFullEnergy.nativeMu G x y) vol ∧
    (∀ᵐ p ∂vol, ‖T3NativeFullEnergy.nativeMu G x y p‖ ≤ bound x y) := by
  exact ⟨bound_nonneg x y, hsmall,
    fun p => (pointwise_bound hS G x y p).trans_lt hsmall,
    (measurable G x y).aestronglyMeasurable,
    ae_of_all vol (pointwise_bound hS G x y)⟩
end Bolza.T3NativeAnalyticInputsBoundEq

run_cmd do
  for n in [``Bolza.T3NativeAnalyticInputsBoundEq.bound,
      ``Bolza.T3NativeAnalyticInputsBoundEq.bound_nonneg,
      ``Bolza.T3NativeAnalyticInputsBoundEq.measurable,
      ``Bolza.T3NativeAnalyticInputsBoundEq.pointwise_bound,
      ``Bolza.T3NativeAnalyticInputsBoundEq.small_inputs] do
    let info ← Lean.getConstInfo n
    if info.type.hasSorry then Lean.throwError m!"{n}: recovery in TYPE"
    if let some value := info.value? then
      if value.hasSorry then Lean.throwError m!"{n}: recovery in VALUE"
set_option pp.deepTerms true
set_option pp.maxSteps 100000
set_option pp.proofs true in
#print Bolza.T3NativeAnalyticInputsBoundEq.bound
#print axioms Bolza.T3NativeAnalyticInputsBoundEq.bound
set_option pp.proofs true in
#print Bolza.T3NativeAnalyticInputsBoundEq.bound_nonneg
#print axioms Bolza.T3NativeAnalyticInputsBoundEq.bound_nonneg
set_option pp.proofs true in
#print Bolza.T3NativeAnalyticInputsBoundEq.measurable
#print axioms Bolza.T3NativeAnalyticInputsBoundEq.measurable
set_option pp.proofs true in
#print Bolza.T3NativeAnalyticInputsBoundEq.pointwise_bound
#print axioms Bolza.T3NativeAnalyticInputsBoundEq.pointwise_bound
set_option pp.proofs true in
#print Bolza.T3NativeAnalyticInputsBoundEq.small_inputs
#print axioms Bolza.T3NativeAnalyticInputsBoundEq.small_inputs
