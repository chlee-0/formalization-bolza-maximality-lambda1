/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYFiniteReplay.TrialIntegerInterval

/-! The three constant weights, the four weights for a single cuff, and
the two weights for a pair of cuffs, from the trial evaluator. All weights have units
`2^-62` and already include the multiplicity of a lower-triangle entry. -/

set_option autoImplicit false

namespace Bolza.KYFiniteReplay.TrialIntegerPhaseWeights

open TrialIntegerInterval (Interval scale mul contains_scale contains_mul)

def constant (z w : ℤ) : List Interval :=
  [(z * z * 2 ^ 62, 0), (2 * z * w * 2 ^ 62, 0), (w * w * 2 ^ 62, 0)]

def one (z₀ z₁ z : ℤ) (p : Interval × Interval) : List Interval :=
  [scale (2 * z₀ * z * 2 ^ 31) p.1, scale (2 * z₁ * z * 2 ^ 31) p.1,
    scale (z * z) (mul p.1 p.1), scale (16 * z * z) (mul p.2 p.2)]

def two (z w : ℤ) (p q : Interval × Interval) : List Interval :=
  [scale (2 * z * w) (mul p.1 q.1), scale (32 * z * w) (mul p.2 q.2)]

private theorem point_contains (z : ℤ) : Interval.Contains (z, 0) (z : ℝ) := by
  simp [Interval.Contains]

theorem constant_contains (z w : ℤ) :
    List.Forall₂ Interval.Contains (constant z w)
      [2 ^ (62 : ℕ) * (z : ℝ) ^ 2, 2 ^ (62 : ℕ) * (2 * (z : ℝ) * (w : ℝ)),
        2 ^ (62 : ℕ) * (w : ℝ) ^ 2] := by
  refine .cons ?_ (.cons ?_ (.cons ?_ .nil))
  · convert point_contains (z * z * 2 ^ 62) using 1
    push_cast
    ring
  · convert point_contains (2 * z * w * 2 ^ 62) using 1
    push_cast
    ring
  · convert point_contains (w * w * 2 ^ 62) using 1
    push_cast
    ring

theorem one_contains (z₀ z₁ z : ℤ) {p : Interval × Interval} {c s : ℝ}
    (hc : p.1.Contains ((2 : ℝ) ^ (31 : ℕ) * c))
    (hs : p.2.Contains ((2 : ℝ) ^ (31 : ℕ) * s)) :
    List.Forall₂ Interval.Contains (one z₀ z₁ z p)
      [2 ^ (62 : ℕ) * (2 * (z₀ : ℝ) * (c * (z : ℝ))),
        2 ^ (62 : ℕ) * (2 * (z₁ : ℝ) * (c * (z : ℝ))),
        2 ^ (62 : ℕ) * (c * (z : ℝ)) ^ 2,
        2 ^ (62 : ℕ) * (4 * s * (z : ℝ)) ^ 2] := by
  refine .cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ .nil)))
  · convert contains_scale (2 * z₀ * z * 2 ^ 31) hc using 1
    push_cast
    ring
  · convert contains_scale (2 * z₁ * z * 2 ^ 31) hc using 1
    push_cast
    ring
  · convert contains_scale (z * z) (contains_mul hc hc) using 1
    push_cast
    ring
  · convert contains_scale (16 * z * z) (contains_mul hs hs) using 1
    push_cast
    ring

theorem two_contains (z w : ℤ) {p q : Interval × Interval} {c s C S : ℝ}
    (hc : p.1.Contains ((2 : ℝ) ^ (31 : ℕ) * c))
    (hs : p.2.Contains ((2 : ℝ) ^ (31 : ℕ) * s))
    (hC : q.1.Contains ((2 : ℝ) ^ (31 : ℕ) * C))
    (hS : q.2.Contains ((2 : ℝ) ^ (31 : ℕ) * S)) :
    List.Forall₂ Interval.Contains (two z w p q)
      [2 ^ (62 : ℕ) * (2 * (c * (z : ℝ)) * (C * (w : ℝ))),
        2 ^ (62 : ℕ) * (2 * (4 * s * (z : ℝ)) * (4 * S * (w : ℝ)))] := by
  refine .cons ?_ (.cons ?_ .nil)
  · convert contains_scale (2 * z * w) (contains_mul hc hC) using 1
    push_cast
    ring
  · convert contains_scale (32 * z * w) (contains_mul hs hS) using 1
    push_cast
    ring

end Bolza.KYFiniteReplay.TrialIntegerPhaseWeights

#print axioms Bolza.KYFiniteReplay.TrialIntegerPhaseWeights.constant_contains
#print axioms Bolza.KYFiniteReplay.TrialIntegerPhaseWeights.one_contains
#print axioms Bolza.KYFiniteReplay.TrialIntegerPhaseWeights.two_contains
