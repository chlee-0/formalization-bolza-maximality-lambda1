/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.KYFiniteReplay.Analytic
public import Bolza.KYFiniteReplay.TwoPathIntervals
import Mathlib.Tactic.Positivity

@[expose] public section
set_option autoImplicit false

namespace Bolza.KYFiniteReplay.ThreePathIntervals

open Basic (Cell Interval Problem)
open Analytic (Scalars ScalarEnclosure)
open scoped BigOperators

/-- Lower half-length and upper absolute twist of the current cell. -/
def halfLength (Q : Cell) (i : Fin 3) : ℚ := Q.lengths.lo i / 2

def upperTwist (Q : Cell) (i : Fin 3) : ℚ := max (-(Q.twists i).lo) (Q.twists i).hi

/-- Scalar lookups for the three-path rejection test. The seam uses
the third cuff's upper half-length and the crossing offsets use the
lower half-lengths and upper absolute twists. -/
structure Endpoints (S : Scalars) (Q : Cell) where
  lowerCosh : Fin 3 → Interval
  lowerSinh : Fin 3 → Interval
  upperCosh : Fin 3 → Interval
  offsetCosh : Fin 3 → Interval
  offsetSinh : Fin 3 → Interval
  meanCosh : Interval
  lowerCosh_at : ∀ i, S.cosh (halfLength Q i) = some (lowerCosh i)
  lowerSinh_at : ∀ i, S.sinh (halfLength Q i) = some (lowerSinh i)
  upperCosh_at : ∀ i, S.cosh (Q.lengths.hi i / 2) = some (upperCosh i)
  offsetCosh_at : ∀ i, S.cosh (halfLength Q i * upperTwist Q i) = some (offsetCosh i)
  offsetSinh_at : ∀ i, S.sinh (halfLength Q i * upperTwist Q i) = some (offsetSinh i)
  meanCosh_at : S.cosh ((∑ i, halfLength Q i) / 3) = some meanCosh
  lowerCosh_nonneg : ∀ i, 0 ≤ (lowerCosh i).lo
  lowerSinh_pos : ∀ i, 0 < (lowerSinh i).lo
  upperCosh_nonneg : ∀ i, 0 ≤ (upperCosh i).lo

namespace Endpoints

variable {S : Scalars} {Q : Cell}

def seamInterval (D : Endpoints S Q) (i : Fin 3) : Interval :=
  TwoPathIntervals.seamBounds (D.lowerCosh i) (D.lowerCosh (i + 1))
    (D.lowerSinh i) (D.lowerSinh (i + 1)) (D.upperCosh (i + 2))

def crossingUpper (D : Endpoints S Q) (i : Fin 3) : ℚ :=
  (D.seamInterval i).hi * (D.offsetCosh i).hi * (D.offsetCosh (i + 1)).hi +
    (D.offsetSinh i).hi * (D.offsetSinh (i + 1)).hi

def Test (D : Endpoints S Q) : Prop :=
  (∑ i, D.crossingUpper i) < 3 * D.meanCosh.lo

/-- The strict rational comparison implies the real endpoint inequality.
The real seam representative uses the upper endpoint of the third cuff's
cosh enclosure. -/
theorem sound {problem : Problem} (D : Endpoints S Q)
    (scalars : ScalarEnclosure problem S)
    (ha : ∀ i, 0 < halfLength Q i) (hh : ∀ i, 0 ≤ upperTwist Q i)
    (htest : D.Test) :
    let A (i : Fin 3) : ℝ := halfLength Q i
    let H (i : Fin 3) : ℝ := upperTwist Q i
    let R (i : Fin 3) : ℝ :=
      ((D.upperCosh (i + 2)).hi + Real.cosh (A i) * Real.cosh (A (i + 1))) /
        (Real.sinh (A i) * Real.sinh (A (i + 1)))
    (∑ i, FoldDistance.argument (R i) (A i * H i) (A (i + 1) * H (i + 1))) <
      3 * Real.cosh ((∑ i, A i) / 3) := by
  let A (i : Fin 3) : ℝ := halfLength Q i
  let H (i : Fin 3) : ℝ := upperTwist Q i
  let R (i : Fin 3) : ℝ :=
    ((D.upperCosh (i + 2)).hi + Real.cosh (A i) * Real.cosh (A (i + 1))) /
      (Real.sinh (A i) * Real.sinh (A (i + 1)))
  have hC {r : ℚ} {I : Interval} (h : S.cosh r = some I) :
      I.contains (Real.cosh (r : ℝ)) := scalars.2.2.1 r I h
  have hS {r : ℚ} {I : Interval} (h : S.sinh r = some I) :
      I.contains (Real.sinh (r : ℝ)) := scalars.2.2.2.1 r I h
  have hX (i : Fin 3) : (D.upperCosh i).contains ((D.upperCosh i).hi : ℝ) :=
    ⟨(hC (D.upperCosh_at i)).1.trans (hC (D.upperCosh_at i)).2, le_rfl⟩
  have hR (i : Fin 3) : (D.seamInterval i).contains (R i) :=
    TwoPathIntervals.seamBounds_contains (D.lowerCosh_nonneg i) (D.lowerCosh_nonneg (i + 1))
      (D.upperCosh_nonneg (i + 2)) (D.lowerSinh_pos i) (D.lowerSinh_pos (i + 1))
      (hC (D.lowerCosh_at i)) (hC (D.lowerCosh_at (i + 1)))
      (hS (D.lowerSinh_at i)) (hS (D.lowerSinh_at (i + 1))) (hX (i + 2))
  have hA (i : Fin 3) : 0 < A i := Rat.cast_pos.mpr (ha i)
  have hOff (i : Fin 3) : 0 ≤ A i * H i := mul_nonneg (hA i).le (Rat.cast_nonneg.mpr (hh i))
  have hR0 (i : Fin 3) : 0 ≤ R i := by
    have hx := (Real.cosh_pos (((Q.lengths.hi (i + 2) / 2 : ℚ) : ℝ))).le.trans
      (hC (D.upperCosh_at (i + 2))).2
    exact div_nonneg (add_nonneg hx (mul_nonneg (Real.cosh_pos _).le (Real.cosh_pos _).le))
      (mul_nonneg (Real.sinh_nonneg_iff.mpr (hA i).le) (Real.sinh_nonneg_iff.mpr (hA (i + 1)).le))
  have hCos (i : Fin 3) : Real.cosh (A i * H i) ≤ ((D.offsetCosh i).hi : ℝ) := by
    simpa only [A, H, Rat.cast_mul] using (hC (D.offsetCosh_at i)).2
  have hSin (i : Fin 3) : Real.sinh (A i * H i) ≤ ((D.offsetSinh i).hi : ℝ) := by
    simpa only [A, H, Rat.cast_mul] using (hS (D.offsetSinh_at i)).2
  have hPoint (i : Fin 3) :
      FoldDistance.argument (R i) (A i * H i) (A (i + 1) * H (i + 1)) ≤
        (D.crossingUpper i : ℝ) := by
    unfold FoldDistance.argument crossingUpper
    push_cast
    have hRh := (hR0 i).trans (hR i).2
    exact add_le_add
      (mul_le_mul (mul_le_mul (hR i).2 (hCos i) (Real.cosh_pos _).le hRh) (hCos (i + 1))
        (Real.cosh_pos _).le (mul_nonneg hRh ((Real.cosh_pos _).le.trans (hCos i))))
      (mul_le_mul (hSin i) (hSin (i + 1)) (Real.sinh_nonneg_iff.mpr (hOff (i + 1)))
        ((Real.sinh_nonneg_iff.mpr (hOff i)).trans (hSin i)))
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun i _ => hPoint i
  have hTestReal : (∑ i, (D.crossingUpper i : ℝ)) < 3 * (D.meanCosh.lo : ℝ) := by
    have hq : ((∑ i, D.crossingUpper i : ℚ) : ℝ) < ((3 * D.meanCosh.lo : ℚ) : ℝ) :=
      Rat.cast_lt.mpr htest
    simpa only [Fin.sum_univ_three, Rat.cast_add, Rat.cast_mul, Rat.cast_ofNat] using hq
  have hmean : (D.meanCosh.lo : ℝ) ≤ Real.cosh ((∑ i, A i) / 3) := by
    simpa only [A, Fin.sum_univ_three, Rat.cast_div, Rat.cast_add, Rat.cast_ofNat] using
      (hC D.meanCosh_at).1
  exact hsum.trans_lt (hTestReal.trans_le (mul_le_mul_of_nonneg_left hmean (by norm_num)))

end Endpoints
end Bolza.KYFiniteReplay.ThreePathIntervals

#print axioms Bolza.KYFiniteReplay.ThreePathIntervals.Endpoints.sound
