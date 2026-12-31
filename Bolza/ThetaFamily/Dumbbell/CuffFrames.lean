/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThetaFamily.Dumbbell.AxisFrames
public import Bolza.ThetaFamily.Dumbbell.NativeFrames
public import Bolza.ThetaFamily.Dumbbell.EndAxes
import Bolza.ThetaFamily.DoubleAtlasCuffMotion
import Bolza.HyperbolicPolygons.FanCoordinates

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.ThetaFamily.Dumbbell.CuffFrames

open scoped UpperHalfPlane MatrixGroups
open HyperbolicPolygons.Hexagon HyperbolicPolygons.Coordinates HyperbolicPolygons.Lines
open HyperbolicPolygons.Frames HyperbolicPolygons.FanCoordinates HyperbolicPolygons.FanCoverage
open HyperbolicPants.Gluing HyperbolicPants.CuffPath
open PaperSkeleton.Theta (Lengths)
open ThetaFamily.CuffCircle ThetaFamily.DoubleAtlasCuffAxis ThetaFamily.DoubleAtlasCuffMotion
open ThetaFamily.Dumbbell.Cuffs ThetaFamily.Dumbbell.EndAxes
open ThetaFamily.Dumbbell.AxisFrames ThetaFamily.Dumbbell.NativeFrames
open ThinPartUniformizingAction (nativeSL2)

/-- In the two chosen plane frames, the positive motion matches the
folded arclength trace and exchanges the inward side with the outward side. -/
def CuffMotion (l : Lengths) (R : Bool → (ℍ ≃ᵢ ℍ)) (i : Fin 3)
    (A₀ : EndAxis l i false) (A₁ : EndAxis l i true) (d : ℝ) : Prop :=
  ∃ a : SL(2, ℝ),
    (∀ u : ℝ, nativeSL2 a (R (endSide i true) (A₁.G u)) =
      R (endSide i false) (A₀.G (d - u))) ∧
    ∀ z : ℍ, form (coord ((R (endSide i false)).symm
        (nativeSL2 a (R (endSide i true) z)))) (EndLine l i false).outward =
      -form (coord z) (EndLine l i true).outward

private theorem positive_cuff_triangle {H : RightAngledHexagon} {j : Fin 3}
    (A : CuffAxis H j) {z : ℍ} (hz : form (coord z) (H.line (cuffIndex j)).outward < 0) :
    0 < ThinPartTriangleSquare.determinant
      (hexagonFrame H (A.G 0)) (hexagonFrame H (A.G (H.length (cuffIndex j))))
      (hexagonFrame H z) := by
  let k := cuffIndex j
  rw [axis_start A, axis_finish A]
  apply positive_in_hexagonFrame
  have hn₀ : k + 1 + 1 ≠ k := by dsimp [k]; fin_cases j <;> decide +kernel
  have hn₁ : k + 1 + 1 ≠ k + 1 := by dsimp [k]; fin_cases j <;> decide +kernel
  exact oriented_det_pos (H.line k) (orientation H) (H.start_mem k) (H.end_mem k)
    (vertex_score_neg H k (k + 1 + 1) hn₀ hn₁)
    (by rw [score_eq]; exact mul_neg_of_neg_of_pos hz (by positivity))
    (orientation_consecutive H k)

private theorem equal_cuff_motion {H K : RightAngledHexagon} {i j : Fin 3}
    (A : CuffAxis H i) (B : CuffAxis K j)
    (hlen : H.length (cuffIndex i) = K.length (cuffIndex j)) (d : ℝ) :
    ∃ a : SL(2, ℝ),
      (∀ u : ℝ, nativeSL2 a (hexagonFrame H (A.G u)) = hexagonFrame K (B.G (d - u))) ∧
      ∀ z : ℍ, form (coord ((hexagonFrame K).symm (nativeSL2 a (hexagonFrame H z))))
          (K.line (cuffIndex j)).outward =
        -form (coord z) (H.line (cuffIndex i)).outward := by
  let U := (axisFrame H i).isometry (axisFrame K j)
  let R := hexagonFrame H
  let S := hexagonFrame K
  let V := S * U * R⁻¹
  have hmove : (∀ u : ℝ, U (A.G u) = B.G u) ∧
      ∀ z : ℍ, form (coord (U z)) (K.line (cuffIndex j)).outward =
        form (coord z) (H.line (cuffIndex i)).outward := cuff_axis_move A B
  obtain ⟨hU, hscore⟩ := hmove
  have hV (z : ℍ) : V (R z) = S (U z) := by
    change S (U (R.symm (R z))) = _
    rw [R.symm_apply_apply]
  let k := cuffIndex i
  let z := H.vertex (k + 1 + 1)
  have hz : form (coord z) (H.line k).outward < 0 := by
    apply H.strict_side <;> dsimp [k] <;> fin_cases i <;> decide +kernel
  have hz' : form (coord (U z)) (K.line (cuffIndex j)).outward < 0 := by
    rw [hscore]
    exact hz
  have hklen : H.length k = K.length (cuffIndex j) := hlen
  have hVdet : 0 < ThinPartTriangleSquare.determinant
      (V (R (A.G 0))) (V (R (A.G (H.length k)))) (V (R z)) := by
    simp only [hV, hU, hklen]
    exact positive_cuff_triangle B hz'
  obtain ⟨a, ha⟩ := native_of_positive_triangle V (positive_cuff_triangle A hz) hVdet
  have hab (z : ℍ) : nativeSL2 a (R z) = S (U z) := by
    rw [← ha, hV]
  obtain ⟨m, hfold, hfoldScore⟩ := line_fold (K.line (cuffIndex j)) B.G B.iso B.carrier d
  have hnorm : NormalizesNative S := hexagonFrame_normalizes K
  obtain ⟨b, hb⟩ := hnorm m
  refine ⟨b * a, ?_, ?_⟩
  · intro u
    change nativeSL2 (b * a) (R (A.G u)) = S (B.G (d - u))
    rw [nativeSL2.map_mul, IsometryEquiv.mul_apply, hab, hU, ← hb, hfold]
  · intro z
    change form (coord (S.symm (nativeSL2 (b * a) (R z)))) (K.line (cuffIndex j)).outward =
      -form (coord z) (H.line (cuffIndex i)).outward
    rw [nativeSL2.map_mul, IsometryEquiv.mul_apply, hab, ← hb, S.symm_apply_apply,
      hfoldScore, hscore]

/-- These two reference frames work for all three gluings, including both
ends of a loop on the same pants. -/
theorem exists_cuff_frames (l : Lengths) :
    ∃ R : Bool → (ℍ ≃ᵢ ℍ), (∀ b, NormalizesNative (R b)) ∧
      ∀ (i : Fin 3) (A₀ : EndAxis l i false) (A₁ : EndAxis l i true) (d : ℝ),
        CuffMotion l R i A₀ A₁ d := by
  refine ⟨fun b => hexagonFrame (hexagon l b), fun b => hexagonFrame_normalizes _, ?_⟩
  intro i A₀ A₁ d
  have h := (end_period l i true).trans (end_period l i false).symm
  unfold period at h
  exact equal_cuff_motion A₁ A₀ (by linarith only [h]) d

end Bolza.ThetaFamily.Dumbbell.CuffFrames
