/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.SpectralTrace.RhoCharacterValues
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The cone contributions to the rho character sum. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.SpectralTrace.RhoCapCoefficients

open scoped BigOperators
open SigmaCapClassesElliptic (coneOrder coneRotation)
open RhoCharacter (rhoChar)
open RhoCharacterValues (trace_cone_eight trace_cone_two trace_cone_three)

private theorem sum_Ico_eight (f : ℕ → ℂ) :
    (∑ n ∈ Finset.Ico 1 8, f n) = f 1 + (f 2 + (f 3 + (f 4 + (f 5 + (f 6 + f 7))))) := by
  rw [show Finset.Ico 1 8 = ({1, 2, 3, 4, 5, 6, 7} : Finset ℕ) by decide +kernel]
  norm_num only [Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert, Finset.mem_singleton,
    or_false, false_or]

private theorem trace_eight (n : ℕ) (hn : n < 8) :
    Matrix.trace (rhoChar (coneRotation 0 ^ n)).val = if n = 0 ∨ n = 4 then 3 else -((-1 : ℂ) ^ n) := by
  have hzero : ((0 : Fin 8) : ℕ) = 0 := rfl
  have hfour : ((4 : Fin 8) : ℕ) = 4 := rfl
  simpa only [Fin.ext_iff, hzero, hfour] using trace_cone_eight (⟨n, hn⟩ : Fin 8)

private theorem cos_eight_one :
    Real.cos (2 * Real.pi * ((1 : ℕ) : ℝ) / ((8 : ℕ) : ℝ)) = Real.sqrt 2 / 2 := by
  rw [show 2 * Real.pi * ((1 : ℕ) : ℝ) / ((8 : ℕ) : ℝ) = Real.pi / 4 by norm_num <;> ring,
    Real.cos_pi_div_four]

private theorem cos_eight_two :
    Real.cos (2 * Real.pi * ((2 : ℕ) : ℝ) / ((8 : ℕ) : ℝ)) = 0 := by
  rw [show 2 * Real.pi * ((2 : ℕ) : ℝ) / ((8 : ℕ) : ℝ) = Real.pi / 2 by norm_num <;> ring,
    Real.cos_pi_div_two]

private theorem cos_eight_three :
    Real.cos (2 * Real.pi * ((3 : ℕ) : ℝ) / ((8 : ℕ) : ℝ)) = -(Real.sqrt 2 / 2) := by
  rw [show 2 * Real.pi * ((3 : ℕ) : ℝ) / ((8 : ℕ) : ℝ) = Real.pi - Real.pi / 4 by norm_num <;> ring,
    Real.cos_pi_sub, Real.cos_pi_div_four]

private theorem cos_eight_four :
    Real.cos (2 * Real.pi * ((4 : ℕ) : ℝ) / ((8 : ℕ) : ℝ)) = -1 := by
  rw [show 2 * Real.pi * ((4 : ℕ) : ℝ) / ((8 : ℕ) : ℝ) = Real.pi by norm_num <;> ring, Real.cos_pi]

private theorem cos_eight_five :
    Real.cos (2 * Real.pi * ((5 : ℕ) : ℝ) / ((8 : ℕ) : ℝ)) = -(Real.sqrt 2 / 2) := by
  rw [show 2 * Real.pi * ((5 : ℕ) : ℝ) / ((8 : ℕ) : ℝ) = Real.pi / 4 + Real.pi by norm_num <;> ring,
    Real.cos_add_pi, Real.cos_pi_div_four]

private theorem cos_eight_six :
    Real.cos (2 * Real.pi * ((6 : ℕ) : ℝ) / ((8 : ℕ) : ℝ)) = 0 := by
  rw [show 2 * Real.pi * ((6 : ℕ) : ℝ) / ((8 : ℕ) : ℝ) = Real.pi / 2 + Real.pi by norm_num <;> ring,
    Real.cos_add_pi, Real.cos_pi_div_two, neg_zero]

private theorem cos_eight_seven :
    Real.cos (2 * Real.pi * ((7 : ℕ) : ℝ) / ((8 : ℕ) : ℝ)) = Real.sqrt 2 / 2 := by
  rw [show 2 * Real.pi * ((7 : ℕ) : ℝ) / ((8 : ℕ) : ℝ) = 2 * Real.pi - Real.pi / 4 by norm_num <;> ring,
    Real.cos_two_pi_sub, Real.cos_pi_div_four]

private theorem sum_order_eight (J : ℝ → ℂ) :
    (∑ n ∈ Finset.Ico 1 (coneOrder 0),
      Matrix.trace (rhoChar (coneRotation 0 ^ n)).val / (coneOrder 0 : ℂ) *
        J (Real.cos (2 * Real.pi * (n : ℝ) / (coneOrder 0 : ℝ)))) =
      (1 / 4) * (J (Real.sqrt 2 / 2) + J (-(Real.sqrt 2 / 2)) - J 0) + (3 / 8) * J (-1) := by
  rw [show coneOrder 0 = 8 from rfl, sum_Ico_eight]
  simp only [cos_eight_one, cos_eight_two, cos_eight_three, cos_eight_four,
    cos_eight_five, cos_eight_six, cos_eight_seven]
  norm_num only [trace_eight 1 (by norm_num), trace_eight 2 (by norm_num), trace_eight 3 (by norm_num),
    trace_eight 4 (by norm_num), trace_eight 5 (by norm_num), trace_eight 6 (by norm_num),
    trace_eight 7 (by norm_num), false_or, or_false, or_true, if_true, if_false] <;> ring

private theorem sum_order_three (J : ℝ → ℂ) :
    (∑ n ∈ Finset.Ico 1 (coneOrder 1),
      Matrix.trace (rhoChar (coneRotation 1 ^ n)).val / (coneOrder 1 : ℂ) *
        J (Real.cos (2 * Real.pi * (n : ℝ) / (coneOrder 1 : ℝ)))) = 0 := by
  have h₁ : Matrix.trace (rhoChar (coneRotation 1 ^ (1 : ℕ))).val = 0 :=
    trace_cone_three 0
  have h₂ : Matrix.trace (rhoChar (coneRotation 1 ^ (2 : ℕ))).val = 0 :=
    trace_cone_three 1
  rw [show coneOrder 1 = 3 from rfl,
    show Finset.Ico 1 3 = ({1, 2} : Finset ℕ) by decide +kernel]
  norm_num only [Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert, Finset.mem_singleton,
    h₁, h₂, zero_div, zero_mul, add_zero]

private theorem sum_order_two (J : ℝ → ℂ) :
    (∑ n ∈ Finset.Ico 1 (coneOrder 2),
      Matrix.trace (rhoChar (coneRotation 2 ^ n)).val / (coneOrder 2 : ℂ) *
        J (Real.cos (2 * Real.pi * (n : ℝ) / (coneOrder 2 : ℝ)))) = -(1 / 2) * J (-1) := by
  rw [show coneOrder 2 = 2 from rfl,
    show Finset.Ico 1 2 = ({1} : Finset ℕ) by decide +kernel, Finset.sum_singleton,
    pow_one, trace_cone_two]
  rw [show 2 * Real.pi * ((1 : ℕ) : ℝ) / ((2 : ℕ) : ℝ) = Real.pi by norm_num <;> ring, Real.cos_pi]
  norm_num <;> ring

theorem sum_character (J : ℝ → ℂ) :
    (∑ i : Fin 3, ∑ n ∈ Finset.Ico 1 (coneOrder i),
      Matrix.trace (rhoChar (coneRotation i ^ n)).val / (coneOrder i : ℂ) *
        J (Real.cos (2 * Real.pi * (n : ℝ) / (coneOrder i : ℝ)))) =
      (1 / 4) * (J (Real.sqrt 2 / 2) + J (-(Real.sqrt 2 / 2)) - J 0) - (1 / 8) * J (-1) := by
  rw [Fin.sum_univ_three, sum_order_eight J, sum_order_three J, sum_order_two J]
  ring

end Bolza.SpectralTrace.RhoCapCoefficients
