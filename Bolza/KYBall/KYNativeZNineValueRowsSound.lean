/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.KYNativeZNineBox
import Mathlib.Data.List.Forall2

/-! Containment for the five node rows that do not differentiate the trial. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.KYBall.KYNativeZNineBox

open S33PsiIntervalArithmetic (Interval)
open S33PsiRoundedComplex (contains_mul contains_point contains_square)

private theorem sub_contains {A B : Interval} {a b : ℝ}
    (ha : A.Contains a) (hb : B.Contains b) : (sub A B).Contains (a - b) := by
  simpa only [sub, sub_eq_add_neg] using Interval.contains_add ha (Interval.contains_neg hb)

theorem valueRows_contains {v : Factors} {A B C : Interval} {a b c J K : ℝ}
    (hJ : v.density.Contains J) (hK : v.fieldDensity.Contains K)
    (ha : A.Contains a) (hb : B.Contains b) (hc : C.Contains c) :
    let F := (a + b) + c
    let U := ((b - c) ^ 2 + (c - a) ^ 2) + (a - b) ^ 2
    List.Forall₂ Interval.Contains (valueRows v A B C)
      [J * F ^ 2, J * F * (1 / 3), K * (1 / 3), K * F, J * U * (1 / 3)] := by
  have hF := Interval.contains_add (Interval.contains_add ha hb) hc
  have hU := Interval.contains_add
    (Interval.contains_add (contains_square (sub_contains hb hc))
      (contains_square (sub_contains hc ha)))
    (contains_square (sub_contains ha hb))
  have hThird := contains_point (1 / 3)
  simp only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] at hThird
  exact .cons (contains_mul hJ (contains_square hF))
    (.cons (contains_mul (contains_mul hJ hF) hThird)
      (.cons (contains_mul hK hThird)
        (.cons (contains_mul hK hF)
          (.cons (contains_mul (contains_mul hJ hU) hThird) .nil))))

/-- A successful comparison bounds each real value in its supplied sample. -/
theorem inside_contains {boxes : List Interval} {samples : List (ℤ × ℤ)} {values : List ℝ}
    (hValues : List.Forall₂ Interval.Contains boxes values) (hCheck : inside boxes samples = true) :
    List.Forall₂ (fun (s : ℤ × ℤ) (x : ℝ) => (((s.1 : ℚ) / 1048576 : ℚ) : ℝ) ≤ x ∧
      x ≤ (((s.2 : ℚ) / 1048576 : ℚ) : ℝ)) samples values := by
  induction hValues generalizing samples with
  | nil =>
    cases samples with
    | nil => exact .nil
    | cons s ss => simp [inside] at hCheck
  | @cons box x boxes xs hx hs ih =>
    cases samples with
    | nil => simp [inside] at hCheck
    | cons sample rest =>
      simp only [inside, Bool.and_eq_true, and_assoc] at hCheck
      obtain ⟨hLo, hHi, hRest⟩ := hCheck
      have hLo' : (((sample.1 : ℚ) / 1048576 : ℚ) : ℝ) ≤ (box.lo : ℝ) :=
        (Rat.cast_le (K := ℝ)).mpr (of_decide_eq_true hLo)
      have hHi' : (box.hi : ℝ) ≤ (((sample.2 : ℚ) / 1048576 : ℚ) : ℝ) :=
        (Rat.cast_le (K := ℝ)).mpr (of_decide_eq_true hHi)
      exact .cons ⟨hLo'.trans hx.1, hx.2.trans hHi'⟩ (ih hRest)

end Bolza.KYBall.KYNativeZNineBox

#print axioms Bolza.KYBall.KYNativeZNineBox.valueRows_contains
#print axioms Bolza.KYBall.KYNativeZNineBox.inside_contains
