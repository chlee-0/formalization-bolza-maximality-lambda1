/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.KYFiniteReplay.Basic
public import Bolza.KYFiniteReplay.Separating
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section
set_option autoImplicit false

namespace Bolza.KYFiniteReplay.SeparatingIntervals

open Basic (Interval)
open Separating (factor)

/-- Use the upper endpoint in the linear term and the lower endpoint
in the positive denominator of the separating factor. -/
def factorUpper (X Y : ℚ) (C : Interval) : ℚ :=
  C.hi + 1 + 2 * X * Y + (X + Y) ^ 2 / (C.lo - 1)

/-- The endpoint check for the separating inequality. Here `C` encloses
`cosh A`, `Z` encloses `cosh (A * e)`, and `T` encloses the threshold cosh.
The three remaining arguments are the upper bounds on the half-length coshes. -/
def Test (X Y M : ℚ) (C Z T : Interval) : Prop :=
  0 ≤ X ∧ 0 ≤ Y ∧ 1 < M ∧ 1 < C.lo ∧ 0 ≤ T.lo ∧
    Z.hi ^ 2 * max (factorUpper X Y C) (factorUpper X Y ⟨M, M⟩) ≤
      (1 + C.lo) * T.lo ^ 2

theorem factor_le_upper (X Y : ℚ) (C : Interval) {c : ℝ}
    (hlo : 1 < C.lo) (hc : C.contains c) :
    factor X Y c ≤ (factorUpper X Y C : ℝ) := by
  have hden : 0 < (C.lo : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast hlo)
  have hfrac := div_le_div_of_nonneg_left (sq_nonneg ((X : ℝ) + (Y : ℝ)))
    hden (sub_le_sub_right hc.1 1)
  simp only [factor, factorUpper]
  push_cast
  linarith only [hc.2, hfrac]

/-- The rational test implies the real comparison used by the physical
separating inequality. The caller supplies the scalar enclosures. -/
theorem sound {X Y M : ℚ} {C Z T : Interval} {A e : ℝ}
    (hTest : Test X Y M C Z T) (hC : C.contains (Real.cosh A))
    (hZ : Z.contains (Real.cosh (A * e)))
    (hT : T.contains (Real.cosh ((7537 / 1000 : ℝ) / 4))) :
    Real.cosh (A * e) ^ 2 * max (factor X Y (Real.cosh A)) (factor X Y M) ≤
      (1 + Real.cosh A) * Real.cosh ((7537 / 1000 : ℝ) / 4) ^ 2 := by
  obtain ⟨hx, hy, hm, hc, ht, h⟩ := hTest
  have hxR : 0 ≤ (X : ℝ) := by exact_mod_cast hx
  have hyR : 0 ≤ (Y : ℝ) := by exact_mod_cast hy
  have hmR : 1 < (M : ℝ) := by exact_mod_cast hm
  have hmDen : 0 < (M : ℝ) - 1 := sub_pos.mpr hmR
  have hmPos : 0 < (M : ℝ) := zero_lt_one.trans hmR
  have hM : factor (X : ℝ) (Y : ℝ) (M : ℝ) =
      (factorUpper X Y ⟨M, M⟩ : ℝ) := by
    simp only [factor, factorUpper]
    push_cast <;> rfl
  have hMax : max (factor X Y (Real.cosh A)) (factor X Y M) ≤
      max (factorUpper X Y C : ℝ) (factorUpper X Y ⟨M, M⟩ : ℝ) :=
    max_le_max (factor_le_upper X Y C hc hC) hM.le
  have hPos : 0 ≤ max (factor (X : ℝ) (Y : ℝ) (Real.cosh A)) (factor X Y M) := by
    apply le_max_of_le_right
    unfold factor
    positivity
  have hLeft := mul_le_mul
    (pow_le_pow_left₀ (Real.cosh_pos _).le hZ.2 2) hMax hPos (sq_nonneg (Z.hi : ℝ))
  have hReal : (Z.hi : ℝ) ^ 2 *
      max (factorUpper X Y C : ℝ) (factorUpper X Y ⟨M, M⟩ : ℝ) ≤
      (1 + (C.lo : ℝ)) * (T.lo : ℝ) ^ 2 := by exact_mod_cast h
  have htR : 0 ≤ (T.lo : ℝ) := by exact_mod_cast ht
  have hcR : 1 < (C.lo : ℝ) := by exact_mod_cast hc
  have hRight := mul_le_mul (add_le_add (le_refl (1 : ℝ)) hC.1)
    (pow_le_pow_left₀ htR hT.1 2) (sq_nonneg (T.lo : ℝ))
    (show 0 ≤ 1 + Real.cosh A by positivity)
  exact hLeft.trans (hReal.trans hRight)

end Bolza.KYFiniteReplay.SeparatingIntervals

#print axioms Bolza.KYFiniteReplay.SeparatingIntervals.factor_le_upper
#print axioms Bolza.KYFiniteReplay.SeparatingIntervals.sound
