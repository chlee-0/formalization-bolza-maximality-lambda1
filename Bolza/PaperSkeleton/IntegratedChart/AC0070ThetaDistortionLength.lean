/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionRange
import Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionTestLengthSum
import Bolza.PaperSkeleton.IntegratedChart.LengthSurfaceEnergy
import Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionLengthWitness
import Bolza.PaperSkeleton.BolzaFN.Point
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The physical length lift in the KY four-piece map, at fixed twist
ratio, with its energy identified with the literal S42 test. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionLength

open MeasureTheory Set
open KYFiniteReplay.Order22PhysicalComparison (tests)
open PaperSkeleton.Theta (Point twist)
open PaperSkeleton.KYGlobal.ShortestMatching (distortionTest)
open PaperSkeleton.WPLeaf (bolzaLength)
open ThetaFamily.CuffCircle (period period_eq)
open HyperbolicPants.Gluing (Piece seamSet)
open ThetaFamily.Double (Double incl)
open ThetaFamily.Dumbbell.DistortionDouble (doubleHomeomorph)
open ThetaFamily.OrbitSurface.DoublePieces (pieceMap)
open ThetaFamily.Symmetry.PantsCongruence (seamReflection)
open LengthTileDomain (motion)
open ThetaFamily.OrbitSurface.ConcreteAtlas (pieceCover thetaHexagon)
open WPNativeBeltramiDifferential (realDet)
open WPNativeQuadraticPullback (upperExpression)
open ThetaChart.ProjectiveDeckCovariance (coeff)
open LengthMap (EnergyOn HalfLengths arcosh_ref ofLen)
open AC0070ThetaDistortionRange (cuff_le_of_distortionTest_neg)
open AC0070ThetaDistortionTestLengthSum (test_lengthEnergy_eq_lengthSum)
open AC0070ThetaDistortionTestSplit (distortionTest_eq)
open scoped BigOperators UpperHalfPlane Topology MatrixGroups

private theorem reference_length_le (i : Fin 3) : BolzaFN.lengths.val i ≤ 3.51 := by
  rw [BolzaFN.lengths_eq]
  change 2 * Real.arcosh (1 + Real.sqrt 2) ≤ 3.51
  linarith only [arcosh_ref.2]

private theorem halfLengths_eq_of_a_eq (H J : HalfLengths) (h : H.a = J.a) : H = J := by
  cases H with
  | mk a ha hA =>
    cases J with
    | mk b hb hB =>
      change a = b at h
      subst b
      rfl

private theorem reference_halfLengths :
    ofLen BolzaFN.lengths.val BolzaFN.lengths.property reference_length_le = LengthMap.bolza := by
  apply halfLengths_eq_of_a_eq
  funext i
  change BolzaFN.lengths.val i / 2 = Real.arcosh (1 + Real.sqrt 2)
  rw [BolzaFN.lengths_eq]
  change (2 * Real.arcosh (1 + Real.sqrt 2)) / 2 = Real.arcosh (1 + Real.sqrt 2)
  ring

/-- The intermediate surface has the Bolza lengths and the target ratios. -/
def intermediate (p : Point) : Point := ⟨BolzaFN.lengths, p.ratios⟩

private theorem fixed_ratio_twist (p : Point) :
    (fun i => period (thetaHexagon p.lengths) i / period (thetaHexagon BolzaFN.lengths) i *
      twist (intermediate p) i) = twist p := by
  funext i
  have hTarget : period (thetaHexagon p.lengths) i = p.lengths.val i :=
    period_eq p.lengths.val p.lengths.property i
  have hReference : period (thetaHexagon BolzaFN.lengths) i = BolzaFN.lengths.val i :=
    period_eq BolzaFN.lengths.val BolzaFN.lengths.property i
  rw [hTarget, hReference]
  change p.lengths.val i / bolzaLength * (bolzaLength * p.ratios i) =
    p.lengths.val i * p.ratios i
  field_simp [BolzaFN.length_pos.ne'] <;> ring

/-- The length leg on the closed double with the unaltered twist ratios.
The returned lift has exactly the energy used by the finite distortion test. -/
theorem exists_regular_length_lift (p : Point) (htest : distortionTest tests p < 0) :
    let K := thetaHexagon BolzaFN.lengths
    let J := thetaHexagon p.lengths
    let t := twist (intermediate p)
    letI := ThinPartAmbientCharts.action (pieceCover K t).G
    ∃ (F : Double K t ≃ₜ Double J (twist p)) (U : ℍ ≃ₜ ℍ) (k : ℝ) (A : Set ℍ),
      (∀ z, (pieceCover J (twist p)).pr (U z) = F ((pieceCover K t).pr z)) ∧
      (∀ z : ℍ, ∃ C, ∃ s ∈ 𝓝 (z : ℂ), LipschitzOnWith C (upperExpression U) s) ∧
      0 < k ∧ k < 1 ∧ IsCompact A ∧
      IsFundamentalDomain (pieceCover K t).G A (volume : Measure ℍ) ∧
      (∀ᵐ z : ℍ, DifferentiableAt ℝ (upperExpression U) (z : ℂ) ∧
        0 < realDet (fderiv ℝ (upperExpression U) (z : ℂ)) ∧ ‖coeff U (z : ℂ)‖ ≤ k) ∧
      EnergyOn k (tests.lengthEnergy p) U A := by
  dsimp only
  have hcap := cuff_le_of_distortionTest_neg p htest
  have h := LengthSurfaceEnergy.exists_regular_theta_length_lift BolzaFN.lengths p.lengths
    (twist (intermediate p)) reference_length_le hcap
  dsimp only at h
  rw [fixed_ratio_twist p, reference_halfLengths, ← test_lengthEnergy_eq_lengthSum p hcap] at h
  exact h

/-- The same length lift whose energy is read by the test also has the
tile equations needed for source and target seam reflections. -/
theorem exists_reflecting_test_length_lift (p : Point) (htest : distortionTest tests p < 0) :
    let K := thetaHexagon BolzaFN.lengths
    let J := thetaHexagon p.lengths
    let t := twist (intermediate p)
    letI := ThinPartAmbientCharts.action (pieceCover K t).G
    ∃ (L : Piece K ≃ₜ Piece J) (hSeam : ∀ x, L x ∈ seamSet J ↔ x ∈ seamSet K)
      (F : Double K t ≃ₜ Double J (twist p)) (U : ℍ ≃ₜ ℍ) (k : ℝ) (A : Set ℍ)
      (a b : Bool × Bool → SL(2, ℝ)),
      (∀ j x, F (incl K t j x) = incl J (twist p) j (doubleHomeomorph L hSeam x)) ∧
      (∀ j x, F (incl K t j (seamReflection K x)) =
        incl J (twist p) j (seamReflection J (doubleHomeomorph L hSeam x))) ∧
      (∀ z, (pieceCover J (twist p)).pr (U z) = F ((pieceCover K t).pr z)) ∧
      (∀ j (x : Piece K), (pieceCover K t).pr (motion a j x.val) = pieceMap K t j x) ∧
      (∀ j (x : Piece K), U (motion a j x.val) = motion b j (L x).val) ∧
      (∀ z : ℍ, ∃ C, ∃ s ∈ 𝓝 (z : ℂ), LipschitzOnWith C (upperExpression U) s) ∧
      0 < k ∧ k < 1 ∧ IsCompact A ∧
      IsFundamentalDomain (pieceCover K t).G A (volume : Measure ℍ) ∧
      EnergyOn k (tests.lengthEnergy p) U A := by
  dsimp only
  have hcap := cuff_le_of_distortionTest_neg p htest
  have h := AC0070ThetaDistortionLengthWitness.exists_reflecting_length_lift
    BolzaFN.lengths p.lengths (twist (intermediate p)) reference_length_le hcap
  dsimp only at h
  rw [fixed_ratio_twist p, reference_halfLengths, ← test_lengthEnergy_eq_lengthSum p hcap] at h
  exact h

/-- The physical Bolza point itself reaches the length lift with zero
length energy and zero twist penalty. -/
theorem distortionTest_bolzaPoint_lt_zero : distortionTest tests BolzaFN.point < 0 := by
  have hq : tests.lengthEnergy BolzaFN.point = 0 := by
    rw [test_lengthEnergy_eq_lengthSum BolzaFN.point reference_length_le]
    change LengthMap.lengthSum LengthMap.bolza
      (ofLen BolzaFN.lengths.val BolzaFN.lengths.property reference_length_le) = 0
    rw [reference_halfLengths, LengthMap.lengthSum_bolza]
  have hS : (∑ i, (BolzaFN.point.ratios i - WPLeaf.bolzaRatio) ^ 2) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    change (WPLeaf.bolzaRatio - WPLeaf.bolzaRatio) ^ 2 = 0
    simp
  rw [distortionTest_eq, hq, hS]
  norm_num

end Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionLength

#print axioms Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionLength.exists_regular_length_lift
#print axioms Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionLength.exists_reflecting_test_length_lift
