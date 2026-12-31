/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThetaFamily.DoubleAtlasCuffArclength
public import Bolza.ThetaFamily.DoubleAtlasCuffCases
public import Bolza.ThetaFamily.DoubleAtlasCuffMotion

@[expose] public section
noncomputable section

namespace Bolza.ThetaFamily.DoubleAtlasCuffFoot

open scoped UpperHalfPlane
open Set
open HyperbolicPolygons.Hexagon HyperbolicPolygons.Lines
open HyperbolicPants.Gluing HyperbolicPants.CuffPath
open ThetaFamily.CuffCircle ThetaFamily.Reflection
open ThetaFamily.DoubleAtlasCuffArclength ThetaFamily.DoubleAtlasCuffCases ThetaFamily.DoubleAtlasCuffMotion

/-- Lift the second half-cuff through the arclength origin using its negative
representative. This is the interval used at the start seam foot. -/
theorem cuffParam_negative_half (H : RightAngledHexagon) (j : Fin 3) (u : unitInterval) :
    cuffParam H j ((-(H.length (cuffIndex j) * (u : ℝ)) : ℝ) : AddCircle (period H j)) =
      right H (half H j u) := by
  have he : ((period H j - H.length (cuffIndex j) * (u : ℝ) : ℝ) : AddCircle (period H j)) =
      ((-(H.length (cuffIndex j) * (u : ℝ)) : ℝ) : AddCircle (period H j)) := by
    rw [sub_eq_add_neg, AddCircle.coe_add, AddCircle.coe_period, zero_add]
  rw [← he]
  exact cuffParam_right_half H j u

/-- Unfolding the second piece across the seam at arclength zero gives
the negative branch of the same complete oriented cuff axis. -/
theorem reflect_start_half (H : RightAngledHexagon) (j : Fin 3) (G : ℝ → ℍ)
    (hG : Isometry G) (hL : range G = (H.line (cuffIndex j)).carrier)
    (haxis : ∀ u : unitInterval, G (H.length (cuffIndex j) * (u : ℝ)) = (half H j u).val)
    (u : unitInterval) :
    reflect (H.line (seamIndex (j - 1))) (half H j u).val =
      G (-(H.length (cuffIndex j) * (u : ℝ))) := by
  have h₀ : G 0 = (start H j).val := by
    calc
      G 0 = (half H j 0).val := by
        have h := haxis 0
        change G (H.length (cuffIndex j) * 0) = _ at h
        rw [mul_zero] at h
        exact h
      _ = _ := congrArg (fun z : Piece H => z.val) (half H j).source
  have hactive := start_foot_active H j
  have hs : G 0 ∈ (H.line (seamIndex (j - 1))).carrier := h₀.symm ▸ hactive.1
  have he := reflect_on_line (H.line (cuffIndex j)) (H.line (seamIndex (j - 1)))
    hactive.2.1 G hG hL 0 (H.length (cuffIndex j) * (u : ℝ)) hs
  rw [haxis u, mul_zero, zero_sub] at he
  exact he

/-- At the far foot the unfolded second half uses arclength
`period H j - length * u` on the same complete oriented cuff axis. -/
theorem reflect_finish_half (H : RightAngledHexagon) (j : Fin 3) (G : ℝ → ℍ)
    (hG : Isometry G) (hL : range G = (H.line (cuffIndex j)).carrier)
    (haxis : ∀ u : unitInterval, G (H.length (cuffIndex j) * (u : ℝ)) = (half H j u).val)
    (u : unitInterval) :
    reflect (H.line (seamIndex j)) (half H j u).val =
      G (period H j - H.length (cuffIndex j) * (u : ℝ)) := by
  have h₁ : G (H.length (cuffIndex j)) = (finish H j).val := by
    calc
      G (H.length (cuffIndex j)) = (half H j 1).val := by
        have h := haxis 1
        change G (H.length (cuffIndex j) * 1) = _ at h
        rw [mul_one] at h
        exact h
      _ = _ := congrArg (fun z : Piece H => z.val) (half H j).target
  have hactive := finish_foot_active H j
  have hs : G (H.length (cuffIndex j)) ∈ (H.line (seamIndex j)).carrier :=
    h₁.symm ▸ hactive.1
  have he := reflect_on_line (H.line (cuffIndex j)) (H.line (seamIndex j))
    hactive.2.1 G hG hL (H.length (cuffIndex j)) (H.length (cuffIndex j) * (u : ℝ)) hs
  rw [haxis u] at he
  exact he

end Bolza.ThetaFamily.DoubleAtlasCuffFoot
