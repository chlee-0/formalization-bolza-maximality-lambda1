/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYFiniteReplay.LengthPolarization

set_option autoImplicit false

namespace Bolza.KYFiniteReplay.LengthIntervals

open Basic (Interval)
open Analytic (Block Coefficients)
open LengthPolarization (polarEval polarMonomial polarMonomial_cast)
open scoped BigOperators

private def scale (I : Interval) (q : ℚ) : Interval :=
  ⟨min (I.lo * q) (I.hi * q), max (I.lo * q) (I.hi * q)⟩

private theorem scale_contains {I : Interval} {q : ℚ} {a : ℝ} (ha : I.contains a) :
    (scale I q).contains (a * q) := by
  change ((min (I.lo * q) (I.hi * q) : ℚ) : ℝ) ≤ a * (q : ℝ) ∧
    a * (q : ℝ) ≤ ((max (I.lo * q) (I.hi * q) : ℚ) : ℝ)
  simp only [Rat.cast_min, Rat.cast_max, Rat.cast_mul]
  rcases le_total 0 (q : ℝ) with hq | hq
  · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_right ha.1 hq),
      (mul_le_mul_of_nonneg_right ha.2 hq).trans (le_max_right _ _)⟩
  · exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_right ha.2 hq),
      (mul_le_mul_of_nonpos_right ha.1 hq).trans (le_max_left _ _)⟩

/-- Enclosure of a polarized coefficient row at a rational pair of
normalized length vertices. Each signed monomial selects the two
outward endpoints before the row is summed. -/
def polarInterval (row : Fin 10 → Interval) (x y : Fin 3 → ℚ) : Interval :=
  ⟨∑ k, (scale (row k) (polarMonomial x y k)).lo,
   ∑ k, (scale (row k) (polarMonomial x y k)).hi⟩

theorem polarInterval_contains {row : Fin 10 → Interval} {a : Fin 10 → ℝ}
    (h : ∀ k, (row k).contains (a k)) (x y : Fin 3 → ℚ) :
    (polarInterval row x y).contains
      (polarEval a (fun i => (x i : ℝ)) (fun i => (y i : ℝ))) := by
  have hk (k : Fin 10) :
      (scale (row k) (polarMonomial x y k)).contains
        (a k * polarMonomial (fun i => (x i : ℝ)) (fun i => (y i : ℝ)) k) := by
    simpa only [polarMonomial_cast] using
      (scale_contains (q := polarMonomial x y k) (h k))
  unfold polarEval Interval.contains
  constructor
  · simpa only [polarInterval, Rat.cast_sum] using
      (Finset.sum_le_sum (s := Finset.univ) fun k _ => (hk k).1)
  · simpa only [polarInterval, Rat.cast_sum] using
      (Finset.sum_le_sum (s := Finset.univ) fun k _ => (hk k).2)

theorem length_pair_le {B : Block} {a : Coefficients} (ha : a.enclosed B)
    (x y : Fin 3 → ℚ) :
    polarEval a.q (fun i => (x i : ℝ)) (fun i => (y i : ℝ)) ≤
      (polarInterval B.q x y).hi :=
  (polarInterval_contains ha.2.2 x y).2

end Bolza.KYFiniteReplay.LengthIntervals

#print axioms Bolza.KYFiniteReplay.LengthIntervals.polarInterval_contains
#print axioms Bolza.KYFiniteReplay.LengthIntervals.length_pair_le
