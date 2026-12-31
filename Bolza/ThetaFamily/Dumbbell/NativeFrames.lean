/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.HyperbolicPolygons.FanCoverage
public import Bolza.ThetaFamily.Reflection
import Bolza.ThinPartNativeClassification
import Bolza.ThinPartSideOrientation

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.ThetaFamily.Dumbbell.NativeFrames

open scoped UpperHalfPlane MatrixGroups
open HyperbolicPolygons.Hexagon HyperbolicPolygons.FanCoverage
open ThinPartTriangleSquare (determinant)
open ThinPartNativeHalfspaces (coordinates)
open ThinPartUniformizingAction (nativeSL2)
open ThinPartSideOrientation
open ThetaFamily.Reflection (conjugation)

def NormalizesNative (R : ℍ ≃ᵢ ℍ) : Prop :=
  ∀ m : SL(2, ℝ), ∃ a : SL(2, ℝ), ∀ z : ℍ,
    R (nativeSL2 m z) = nativeSL2 a (R z)

theorem determinant_conjugation (x p q : ℍ) :
    determinant (conjugation x) (conjugation p) (conjugation q) = -determinant x p q := by
  unfold determinant coordinates
  change (-p.re - -x.re) * (((-q.re) ^ 2 + q.im ^ 2) - ((-x.re) ^ 2 + x.im ^ 2)) -
    (((-p.re) ^ 2 + p.im ^ 2) - ((-x.re) ^ 2 + x.im ^ 2)) * (-q.re - -x.re) = _
  ring

/-- An isometry preserving one strictly positive triangle is positive. -/
theorem native_of_positive_triangle (f : ℍ ≃ᵢ ℍ) {x p q : ℍ}
    (h : 0 < determinant x p q)
    (hf : 0 < determinant (f x) (f p) (f q)) :
    ∃ a : SL(2, ℝ), f = nativeSL2 a := by
  obtain ⟨a, ha | ha⟩ := ThinPartNativeClassification.classification f
  · exact ⟨a, IsometryEquiv.ext ha⟩
  · rw [ha x, ha p, ha q, native_determinant_pos] at hf
    change 0 < determinant (conjugation x) (conjugation p) (conjugation q) at hf
    rw [determinant_conjugation] at hf
    linarith

/-- A single orientation choice for the entire labelled hexagon. -/
def hexagonFrame (H : RightAngledHexagon) : ℍ ≃ᵢ ℍ :=
  if 0 < orientation H then 1 else conjugation

theorem positive_in_hexagonFrame (H : RightAngledHexagon) {x p q : ℍ}
    (h : 0 < orientation H * determinant x p q) :
    0 < determinant (hexagonFrame H x) (hexagonFrame H p) (hexagonFrame H q) := by
  rcases mul_pos_iff.mp h with ⟨hH, hd⟩ | ⟨hH, hd⟩
  · rw [hexagonFrame, if_pos hH]
    exact hd
  · simpa only [hexagonFrame, if_neg (not_lt.mpr hH.le), determinant_conjugation]
      using neg_pos.mpr hd

theorem native_triangle_in_frame (H : RightAngledHexagon) (m : SL(2, ℝ))
    {x p q : ℍ} (h : 0 < orientation H * determinant x p q) :
    0 < determinant (hexagonFrame H (nativeSL2 m x)) (hexagonFrame H (nativeSL2 m p))
      (hexagonFrame H (nativeSL2 m q)) := by
  apply positive_in_hexagonFrame
  rw [native_determinant, ← mul_div_assoc]
  exact div_pos h (mul_pos (mul_pos (matrixWeight_pos m x) (matrixWeight_pos m p))
    (matrixWeight_pos m q))

theorem hexagonFrame_normalizes (H : RightAngledHexagon) :
    NormalizesNative (hexagonFrame H) := by
  intro m
  let R := hexagonFrame H
  let f := R * nativeSL2 m * R⁻¹
  let x := H.vertex 0
  let p := H.vertex 1
  let q := H.vertex 2
  have h : 0 < orientation H * determinant x p q := orientation_pos_zero H
  have hf (z : ℍ) : f (R z) = R (nativeSL2 m z) := by
    change R (nativeSL2 m (R.symm (R z))) = _
    rw [R.symm_apply_apply]
  have hpos : 0 < determinant (R x) (R p) (R q) := positive_in_hexagonFrame H h
  have himage : 0 < determinant (f (R x)) (f (R p)) (f (R q)) := by
    rw [hf x, hf p, hf q]
    exact native_triangle_in_frame H m h
  obtain ⟨a, ha⟩ := native_of_positive_triangle f hpos himage
  exact ⟨a, fun z => (hf z).symm.trans (congrArg (fun e : ℍ ≃ᵢ ℍ => e (R z)) ha)⟩

end Bolza.ThetaFamily.Dumbbell.NativeFrames
