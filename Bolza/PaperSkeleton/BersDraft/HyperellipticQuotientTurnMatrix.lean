/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThetaFamily.DoubleAtlasTransition
public import Bolza.ThinPartNativeClassification
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientTurnMatrix

open scoped UpperHalfPlane MatrixGroups
open ThinPartUniformizingAction ThinPartNativeClassification ThinPartIsometryAnalytic
open ThetaFamily.DoubleAtlasTransition

/-- The positive rotation that is the hyperbolic half-turn about i. -/
def centerTurn : SL(2, ℝ) := rotation 0 1 (by norm_num)

def lowAnchor : ℍ := ⟨⟨0, 1 / 2⟩, by norm_num⟩

private def flank : ℍ := ⟨⟨3 / 5, 4 / 5⟩, by norm_num⟩

private theorem centerTurn_high : nativeSL2 centerTurn highAnchor = lowAnchor := by
  change nativeSL2 (rotation 0 1 (by norm_num)) highAnchor = lowAnchor
  apply rotation_sends <;> norm_num [highAnchor, lowAnchor]

private theorem centerTurn_reflected_flank : nativeSL2 centerTurn (reflect flank) = flank := by
  change nativeSL2 (rotation 0 1 (by norm_num)) (reflect flank) = flank
  apply rotation_sends <;> norm_num [reflect, flank]

/-- The two imaginary anchors identify the positive part of the motion.
The reflected alternative would fix a second point on the unit semicircle. -/
theorem eq_centerTurn_of_anchors (g : ℍ ≃ᵢ ℍ) (hi : g UpperHalfPlane.I = UpperHalfPlane.I)
    (hh : g highAnchor = lowAnchor) (hfix : ∀ w, g w = w → w = UpperHalfPlane.I) :
    g = nativeSL2 centerTurn := by
  have hci : nativeSL2 centerTurn UpperHalfPlane.I = UpperHalfPlane.I :=
    rotation_fixes_I _ _ _
  have hne : UpperHalfPlane.I ≠ highAnchor := by
    intro he
    have hv := congrArg UpperHalfPlane.im he
    change (1 : ℝ) = 2 at hv
    norm_num at hv
  obtain ⟨a, ha | ha⟩ := classification g
  · exact (IsometryEquiv.ext ha).trans
      (positive_agree_two a centerTurn hne ((ha _).symm.trans (hi.trans hci.symm))
        ((ha _).symm.trans (hh.trans centerTurn_high.symm)))
  · have hri : reflect UpperHalfPlane.I = UpperHalfPlane.I := by
      apply UpperHalfPlane.ext_re_im <;> norm_num [reflect]
    have hrh : reflect highAnchor = highAnchor := genuine_reflection.2
    have hai : nativeSL2 a UpperHalfPlane.I = UpperHalfPlane.I := by
      have he := (ha UpperHalfPlane.I).symm.trans hi
      rwa [hri] at he
    have hah : nativeSL2 a highAnchor = lowAnchor := by
      have he := (ha highAnchor).symm.trans hh
      rwa [hrh] at he
    have hM := positive_agree_two a centerTurn hne (hai.trans hci.symm)
      (hah.trans centerTurn_high.symm)
    have hf := ha flank
    rw [hM, centerTurn_reflected_flank] at hf
    have hv := congrArg UpperHalfPlane.re (hfix flank hf)
    change (3 / 5 : ℝ) = 0 at hv
    norm_num at hv

end Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientTurnMatrix
