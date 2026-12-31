/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.HarmonicBasis
import Bolza.KYBall.HarmonicCoordinates
import Bolza.SphereGeneratorAction

noncomputable section

namespace Bolza.KYBall.HarmonicChart

open Complex GluedCurve CurveAtlas WPNativeBolzaEvaluation
open HarmonicBasis
open HarmonicCoordinates hiding round
open scoped ComplexConjugate

/-- The fixed round coordinate functions on the native Bolza curve. -/
def n (p : Space) (j : Fin 3) : ℝ := (SphereMarking.surface p).val j

private theorem reciprocal_round (a : Affine) (j : Fin 3) :
    n (inclusion true a) j = chartSign true j * HarmonicCoordinates.round a.val.1 j := by
  have h := SphereGeneratorAction.reciprocal_surface (inclusion false (GlobalReciprocal.flip a))
  rw [GlobalReciprocal.restriction_first, GlobalReciprocal.flip_flip, SphereMarking.surface_first] at h
  have hj := congrArg (fun u : SphereMarking.Ambient => u j) h
  fin_cases j <;>
    simpa [n, chartSign, HarmonicCoordinates.round, SphereGeneratorAction.ambient, GlobalReciprocal.flip] using hj

theorem round_in_chart (side : Bool) (k : Kind) (p : FrameRegularity.Patch side k)
    (j : Fin 3) :
    n p.val j = chartSign side j * HarmonicCoordinates.round (QuadraticDifferential.X k (chart side k p.val)) j := by
  let w := chart side k p.val
  have hw : w ∈ parameters k := by
    have h := (chart side k).map_source p.property
    rw [chart_target] at h
    exact h
  have hp : p.val = inclusion side ⟨parameter k w, parameter_on_curve k w hw⟩ :=
    ((chart side k).left_inv p.property).symm.trans (chart_inverse side k w hw)
  change n p.val j = chartSign side j * HarmonicCoordinates.round (QuadraticDifferential.X k w) j
  rw [hp]
  cases side
  · have h := congrArg (fun u : SphereMarking.Ambient => u j)
      (SphereMarking.surface_first ⟨parameter k w, parameter_on_curve k w hw⟩)
    simpa [n, chartSign, HarmonicCoordinates.round, QuadraticDifferential.X] using h
  · exact reciprocal_round ⟨parameter k w, parameter_on_curve k w hw⟩ j

/-- The KY combinations use the genuine quadratic coefficients even at ramification. -/
theorem quadratic_in_chart (side : Bool) (k : Kind) (w : ℂ) (j : Fin 3) :
    (T3Corrector.dt j : ℂ) * QuadraticDifferential.sourceCoefficient j side k w =
      (chartSign side j : ℂ) * numerator j (QuadraticDifferential.X k w) *
        QuadraticDifferential.alpha k w ^ 2 := by
  cases side <;> fin_cases j <;>
    norm_num [T3Corrector.dt, QuadraticDifferential.sourceCoefficient,
      QuadraticDifferential.coefficient, QuadraticDifferential.weight, chartSign, numerator] <;> ring

/-- In the unbranched graph the intrinsic coefficient is precisely the KY monomial. -/
theorem q_in_graph (j : Fin 3) (p : Affine) (hy : p.val.2 ≠ 0) (w : ℂ)
    (hw : w ∈ parameters (.graph p hy)) :
    QuadraticDifferential.coefficient j false (.graph p hy) w = q j w :=
  T3QuadraticDictionary.monomial_graph j p hy w hw

/-- The common scalar in the KY Beltrami coefficients in a native chart.
The squared residue coefficient avoids division by the sphere branch polynomial. -/
def chartFactor (G : Geometry) (side : Bool) (k : Kind) (p : FrameRegularity.Patch side k) : ℂ :=
  (scale G : ℂ) * conj (QuadraticDifferential.alpha k (chart side k p.val) ^ 2) /
    (G.rho side k p : ℂ)

theorem mu_in_chart (G : Geometry) (j : Fin 3) (side : Bool) (k : Kind)
    (p : FrameRegularity.Patch side k) :
    WPNativeBeltramiField.coefficients (mu G j).val side k p =
      chartFactor G side k p * (chartSign side j : ℂ) *
        conj (numerator j (QuadraticDifferential.X k (chart side k p.val))) := by
  change WPNativeBeltramiField.coefficients (T3QuadraticDictionary.field G (coordinates G j)).val
    side k p = _
  rw [T3QuadraticDictionary.field_coefficients, local_axis]
  have h := congrArg (fun z : ℂ => (scale G : ℂ) * conj z / (G.rho side k p : ℂ))
    (quadratic_in_chart side k (chart side k p.val) j)
  simp only [map_mul, Complex.conj_ofReal] at h
  unfold QuadraticDifferential.beltrami QuadraticDifferential.sourceField chartFactor
  convert h using 1 <;> simp only [div_eq_mul_inv] <;> ring

end Bolza.KYBall.HarmonicChart
