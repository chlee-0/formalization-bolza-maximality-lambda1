/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.LocalMaximalityCurveMu
public import Bolza.T3NativeWPUnits

/-! Holomorphy of the normalized native coefficient on the original charts. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768
set_option backward.isDefEq.respectTransparency false

namespace Bolza.NativeFamilyHol

open Complex GluedCurve CurveAtlas
open scoped ComplexConjugate

attribute [local irreducible] LocalMaximalityCurveMetric.bundle

variable (G : WPNativeBolzaEvaluation.Geometry)

/-- The holomorphy premise of every member of the native family. -/
theorem native_hhol (x y : Fin 3 → ℝ) (i : Bool) (k : Kind) :
    DifferentiableOn ℂ
      (fun z => (LocalMaximalityCurveRho.coordinate (g0 := G.metric) i k z : ℂ) *
        conj (LocalMaximalityCurveMu.chartValue
          (T3QuadraticDictionary.mu G (T3NativeWPUnits.normalizedDirection G x y)) i k z))
      (chart i k).target := by
  have hg : DifferentiableOn ℂ (QuadraticNorm.parameterCombination (T3QuadraticDictionary.quadraticCoordinates (T3NativeWPUnits.normalizedDirection G x y)) i k)
      (chart i k).target := by
    intro w hw
    rw [chart_target] at hw
    exact ((QuadraticNorm.parameterCombination_analytic (T3QuadraticDictionary.quadraticCoordinates (T3NativeWPUnits.normalizedDirection G x y)) i k w hw).differentiableAt
      (by simp)).differentiableWithinAt
  refine hg.congr fun z hz => ?_
  simp only [LocalMaximalityCurveMu.chartValue, dif_pos hz]
  rw [LocalMaximalityCurveRho.coordinate_eq (g0 := G.metric) MeasurableFrame.canonicalCover
    G.rho G.compatible G.assembled i k z hz]
  have hρ : ((G.rho i k ⟨(chart i k).symm z, (chart i k).map_target hz⟩ : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (G.positive i k _).ne'
  have hcomb : QuadraticNorm.combination (T3QuadraticDictionary.quadraticCoordinates (T3NativeWPUnits.normalizedDirection G x y)) i k
      ⟨(chart i k).symm z, (chart i k).map_target hz⟩ =
      QuadraticNorm.parameterCombination (T3QuadraticDictionary.quadraticCoordinates (T3NativeWPUnits.normalizedDirection G x y)) i k z := by
    simp only [QuadraticNorm.combination, QuadraticNorm.parameterCombination,
      QuadraticDifferential.sourceField]
    rw [(chart i k).right_inv hz]
  simp only [T3QuadraticDictionary.mu, QuadraticNorm.mu, map_div₀, Complex.conj_conj,
    Complex.conj_ofReal]
  rw [hcomb, ← mul_div_assoc, mul_div_cancel_left₀ _ hρ]

end Bolza.NativeFamilyHol

#print axioms Bolza.NativeFamilyHol.native_hhol
