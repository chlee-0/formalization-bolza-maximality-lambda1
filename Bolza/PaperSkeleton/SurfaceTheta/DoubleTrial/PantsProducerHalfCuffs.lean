/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.SurfaceTheta.DoubleTrial.PantsProducerCuff
public import Bolza.ThetaFamily.DoubleAtlasCuffFoot
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.SurfaceTheta.DoubleTrial.PantsProducerHalfCuffs

open HyperbolicPolygons.Hexagon HyperbolicPants.Gluing HyperbolicPants.CuffPath
open ThetaFamily.CuffCircle ThetaFamily.DoubleAtlasCuffArclength
open ThetaFamily.DoubleAtlasCuffFoot PantsProducerCuff

/-- The producer and native half-cuff parameters run in opposite directions
on the first and third cuffs. -/
def nativeHalfParam (i : Fin 3) (u : unitInterval) : unitInterval :=
  if i = 1 then u else unitInterval.symm u

/-- The producer's negative arclength half is the native left piece. -/
theorem cuffParam_producer_left (H : RightAngledHexagon) (i : Fin 3) (u : unitInterval) :
    cuffParam H i (nativeArclength (period H i) i
      ((-(H.length (cuffIndex i) * (u : ℝ)) : ℝ) : AddCircle (period H i))) =
      left H (half H i (nativeHalfParam i u)) := by
  by_cases hi : i = 1
  · rw [nativeArclength, if_pos hi, nativeHalfParam, if_pos hi, ← AddCircle.coe_neg, neg_neg]
    exact cuffParam_left_half H i u
  · rw [nativeArclength, if_neg hi, nativeHalfParam, if_neg hi, ← AddCircle.coe_add]
    have h : -(H.length (cuffIndex i) * (u : ℝ)) + period H i / 2 =
        H.length (cuffIndex i) * ((unitInterval.symm u : unitInterval) : ℝ) := by
      rw [unitInterval.coe_symm_eq, period]
      ring
    rw [h]
    exact cuffParam_left_half H i (unitInterval.symm u)

/-- The producer's positive arclength half is the native right piece. -/
theorem cuffParam_producer_right (H : RightAngledHexagon) (i : Fin 3) (u : unitInterval) :
    cuffParam H i (nativeArclength (period H i) i
      ((H.length (cuffIndex i) * (u : ℝ) : ℝ) : AddCircle (period H i))) =
      right H (half H i (nativeHalfParam i u)) := by
  by_cases hi : i = 1
  · rw [nativeArclength, if_pos hi, nativeHalfParam, if_pos hi, ← AddCircle.coe_neg]
    exact cuffParam_negative_half H i u
  · rw [nativeArclength, if_neg hi, nativeHalfParam, if_neg hi, ← AddCircle.coe_add]
    have h : H.length (cuffIndex i) * (u : ℝ) + period H i / 2 =
        period H i - H.length (cuffIndex i) * ((unitInterval.symm u : unitInterval) : ℝ) := by
      rw [unitInterval.coe_symm_eq, period]
      ring
    rw [h]
    exact cuffParam_right_half H i (unitInterval.symm u)

#print axioms cuffParam_producer_left
#print axioms cuffParam_producer_right

end Bolza.PaperSkeleton.SurfaceTheta.DoubleTrial.PantsProducerHalfCuffs
