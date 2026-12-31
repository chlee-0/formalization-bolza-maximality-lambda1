/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThetaFamily.DoubleAtlasBall
public import Bolza.ThinPartConjugatedGeometry

@[expose] public section
noncomputable section

namespace Bolza.ThetaFamily.OrbitSurface.ReflectionVolume

open scoped UpperHalfPlane MatrixGroups
open MeasureTheory
open ThetaFamily.Reflection (conjugation conjugation_coe)
open ThetaFamily.DoubleAtlasBall (pieceOrientation)
open ThinPartUniformizingAction (nativeSL2)

private def reversalMatrix : GL (Fin 2) ℝ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![-1, 0; 0, 1] (by norm_num [Matrix.det_fin_two_of])

private theorem reversalMatrix_det : reversalMatrix.det.val = -1 := by
  change Matrix.det (!![-1, 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ) = _
  norm_num [Matrix.det_fin_two_of]

/-- The reversal used in the second piece is the native action of the
negative determinant diagonal matrix. -/
private theorem conjugation_eq_smul (z : ℍ) : conjugation z = reversalMatrix • z := by
  apply UpperHalfPlane.ext
  rw [conjugation_coe, UpperHalfPlane.coe_smul, UpperHalfPlane.σ, reversalMatrix_det,
    if_neg (by norm_num : ¬ (0 : ℝ) < -1)]
  have hnum : UpperHalfPlane.num reversalMatrix (z : ℂ) = -(z : ℂ) := by
    change ((-1 : ℝ) : ℂ) * (z : ℂ) + ((0 : ℝ) : ℂ) = _
    simp
  have hden : UpperHalfPlane.denom reversalMatrix (z : ℂ) = 1 := by
    change ((0 : ℝ) : ℂ) * (z : ℂ) + ((1 : ℝ) : ℂ) = _
    simp
  simp [hnum, hden, Complex.star_def]

theorem conjugation_measurePreserving :
    MeasurePreserving (conjugation : ℍ → ℍ) (volume : Measure ℍ) volume := by
  have h : (conjugation : ℍ → ℍ) = (reversalMatrix • ·) :=
    funext conjugation_eq_smul
  rw [h]
  exact measurePreserving_smul _ _

/-- Both hexagon orientations preserve the native hyperbolic measure. -/
theorem pieceOrientation_measurePreserving (b : Bool) :
    MeasurePreserving (pieceOrientation b : ℍ → ℍ) (volume : Measure ℍ) volume := by
  cases b
  · exact MeasurePreserving.id volume
  · exact conjugation_measurePreserving

/-- A change from a piece coordinate to a developed chart preserves volume. -/
theorem pieceMotion_measurePreserving (b : Bool) (a : SL(2, ℝ)) :
    MeasurePreserving (nativeSL2 a ∘ pieceOrientation b) (volume : Measure ℍ) volume :=
  (ThinPartConjugatedGeometry.native_measurePreserving a).comp (pieceOrientation_measurePreserving b)

end Bolza.ThetaFamily.OrbitSurface.ReflectionVolume
