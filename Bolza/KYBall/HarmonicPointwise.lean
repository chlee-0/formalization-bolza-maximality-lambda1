/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.HarmonicChart
import Bolza.KYBall.HarmonicDirection
import Bolza.KYBall.HarmonicSphere

noncomputable section

namespace Bolza.KYBall.HarmonicPointwise

open Complex GluedCurve WPNativeBolzaEvaluation
open HarmonicBasis HarmonicChart
open HarmonicCoordinates hiding round
open scoped ComplexConjugate

/-- KY's pointwise Gram identity in the canonical orthonormal frame.
Every point of the native curve is covered, including all ramification points. -/
theorem gram (G : Geometry) (p : Space) (i j : Fin 3) :
    2 * (selected G i p * conj (selected G j p)).re =
      S G p * (delta i j - n p i * n p j) := by
  let C := MeasurableFrame.canonicalCover
  obtain ⟨l, hl⟩ := C.mem_cell p
  let P := C.cellLift l ⟨p, hl⟩
  have hμ (m : Fin 3) :
      selected G m p = chartFactor G (C.side l) (C.kind l) P *
        (chartSign (C.side l) m : ℂ) *
          conj (numerator m (QuadraticDifferential.X (C.kind l) (CurveAtlas.chart (C.side l) (C.kind l) p))) := by
    rw [selected, BeltramiEnergy.selected_of_mem C _ hl]
    rw [← T3QuadraticDictionary.field_coefficients G (coordinates G m)]
    exact mu_in_chart G m (C.side l) (C.kind l) P
  have hn (m : Fin 3) : n p m = chartSign (C.side l) m *
      HarmonicCoordinates.round (QuadraticDifferential.X (C.kind l) (CurveAtlas.chart (C.side l) (C.kind l) p)) m :=
    round_in_chart (C.side l) (C.kind l) P m
  simp only [S, hμ, hn]
  exact HarmonicSphere.scaledGram (C.side l) _ (chartFactor G (C.side l) (C.kind l) P) i j

private theorem direction_square (a : Fin 3 → ℂ) (ξ : Fin 3 → ℝ) :
    2 * ‖∑ i : Fin 3, (ξ i : ℂ) * a i‖ ^ 2 =
      ∑ i : Fin 3, ∑ j : Fin 3, ξ i * ξ j * (2 * (a i * conj (a j)).re) := by
  simp only [Fin.sum_univ_three, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
    Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im]
  ring

private theorem round_contraction (s : ℝ) (u ξ : Fin 3 → ℝ) :
    (∑ i : Fin 3, ∑ j : Fin 3, ξ i * ξ j * (s * (delta i j - u i * u j))) =
      s * ((∑ i : Fin 3, ξ i ^ 2) - (∑ i : Fin 3, ξ i * u i) ^ 2) := by
  norm_num [Fin.sum_univ_three, delta] <;> ring

/-- Exact projection of the direction square onto the plane normal to the round vector. -/
theorem direction_pointwise_eq (G : Geometry) (ξ : Fin 3 → ℝ) (p : Space) :
    2 * ‖directionCoefficient G ξ p‖ ^ 2 =
      S G p * ((∑ i : Fin 3, ξ i ^ 2) - (∑ i : Fin 3, ξ i * n p i) ^ 2) := by
  unfold directionCoefficient
  rw [direction_square]
  simp_rw [gram G p]
  exact round_contraction (S G p) (n p) ξ

/-- The second inequality in KY's pointwise direction estimate. -/
theorem direction_pointwise (G : Geometry) (ξ : Fin 3 → ℝ) (p : Space) :
    ‖directionCoefficient G ξ p‖ ^ 2 ≤ S G p * (∑ i : Fin 3, ξ i ^ 2) / 2 := by
  have hs : 0 ≤ S G p := Finset.sum_nonneg (fun i _ => sq_nonneg _)
  have h := direction_pointwise_eq G ξ p
  nlinarith [mul_nonneg hs (sq_nonneg (∑ i : Fin 3, ξ i * n p i))]

/-- The scalar `S` is the sum of physical point-norm squares of the actual fields. -/
theorem S_eq_native (G : Geometry) (p : Space) :
    S G p = ∑ j : Fin 3, WPNativeBeltramiField.pointNormSq (mu G j).val G.metric p := by
  unfold S
  apply Finset.sum_congr rfl
  intro j _
  rw [WPNativeBeltramiField.pointNormSq_eq (mu G j).val (mu G j).property.1
    MeasurableFrame.canonicalCover G.rho G.compatible G.metric G.assembled p]
  change ‖selected G j p‖ ^ 2 = ‖BeltramiEnergy.selected MeasurableFrame.canonicalCover
    (WPNativeBeltramiField.coefficients (T3QuadraticDictionary.field G (coordinates G j)).val) p‖ ^ 2
  rw [T3QuadraticDictionary.field_coefficients] <;> rfl

/-- KY's directional estimate for the actual native field. -/
theorem native_direction_pointwise (G : Geometry) (ξ : Fin 3 → ℝ) (p : Space) :
    WPNativeBeltramiField.pointNormSq (HarmonicDirection.direction G ξ 0).val G.metric p ≤
      S G p * (∑ i : Fin 3, ξ i ^ 2) / 2 := by
  let F := HarmonicDirection.direction G ξ 0
  change WPNativeBeltramiField.pointNormSq F.val G.metric p ≤ _
  rw [WPNativeBeltramiField.pointNormSq_eq F.val F.property.1
    MeasurableFrame.canonicalCover G.rho G.compatible G.metric G.assembled p]
  change ‖BeltramiEnergy.selected MeasurableFrame.canonicalCover
    (WPNativeBeltramiField.coefficients (HarmonicDirection.direction G ξ 0).val) p‖ ^ 2 ≤ _
  rw [HarmonicDirection.selected_direction]
  simpa [directionCoefficient] using direction_pointwise G ξ p

end Bolza.KYBall.HarmonicPointwise
