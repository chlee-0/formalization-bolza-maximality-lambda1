/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYFiniteReplay.PhaseTriangle
import Bolza.KYFiniteReplay.Analytic
import Bolza.KYFiniteReplay.PhaseGrid

set_option autoImplicit false

namespace Bolza.KYFiniteReplay.PhaseTriangleIntervals

open Basic (Interval Problem)
open Analytic (ScalarEnclosure Scalars)

private abbrev Bounds := S33PsiIntervalArithmetic.Interval

private def bounds (I : Interval) : Bounds := ⟨I.lo, I.hi⟩
private def interval (I : Bounds) : Interval := ⟨I.lo, I.hi⟩

private def dotBounds (C S D T : Interval) : Bounds :=
  ((bounds C).mul (bounds D)).add ((bounds S).mul (bounds T))

private def denominator (J : Bounds) : Bounds := ⟨1 + max J.lo 0, 1 + J.hi⟩

private theorem denominator_contains {J : Bounds} {x : ℝ} (hx : J.Contains x)
    (hNonneg : 0 ≤ x) : (denominator J).Contains (1 + x) := by
  simp only [denominator, S33PsiIntervalArithmetic.Interval.Contains, Rat.cast_add,
    Rat.cast_max, Rat.cast_zero, Rat.cast_one]
  exact ⟨add_le_add_right (max_le hx.1 hNonneg) _, add_le_add_right hx.2 _⟩

private theorem denominator_pos (J : Bounds) : 0 < (denominator J).lo := by
  change 0 < 1 + max J.lo 0
  have h : 0 ≤ max J.lo 0 := le_max_right _ _
  linarith only [h]

private def quotient (A B : Interval) (J : Bounds) : Interval :=
  let N := (bounds A).add (bounds B)
  interval ((N.mul (denominator J).reciprocal))

private theorem quotient_contains {A B : Interval} {J : Bounds} {x y d : ℝ}
    (hx : A.contains x) (hy : B.contains y) (hd : J.Contains d) (h0 : 0 ≤ d) :
    (quotient A B J).contains ((x + y) / (1 + d)) := by
  have ha : (bounds A).Contains x := hx
  have hb : (bounds B).Contains y := hy
  have hD := S33PsiIntervalArithmetic.Interval.contains_reciprocal
    (denominator_contains hd h0) (denominator_pos J)
  have h := S33PsiIntervalArithmetic.Interval.contains_mul
    (S33PsiIntervalArithmetic.Interval.contains_add ha hb) hD
  simpa only [quotient, interval, Interval.contains, S33PsiIntervalArithmetic.Interval.Contains,
    div_eq_mul_inv, one_mul] using h

/-- Enclose the endpoints and the tangent intersection. The same endpoint
enclosures are used in the numerator and denominator. -/
def triangle (C S D T : Interval) : Fin 3 → Interval × Interval :=
  let J := dotBounds C S D T
  ![(C, S), (D, T), (PhaseGrid.round (quotient C D J), PhaseGrid.round (quotient S T J))]

theorem contains_vertex {C S D T : Interval} {a b : ℝ}
    (ha : a ≤ b) (hwidth : b - a ≤ Real.pi / 2)
    (hC : C.contains (Real.cos a)) (hS : S.contains (Real.sin a))
    (hD : D.contains (Real.cos b)) (hT : T.contains (Real.sin b)) (j : Fin 3) :
    ((triangle C S D T j).1).contains (PhaseTriangle.vertex a b j).1 ∧
      ((triangle C S D T j).2).contains (PhaseTriangle.vertex a b j).2 := by
  have hc : (bounds C).Contains (Real.cos a) := hC
  have hs : (bounds S).Contains (Real.sin a) := hS
  have hd : (bounds D).Contains (Real.cos b) := hD
  have ht : (bounds T).Contains (Real.sin b) := hT
  have hJ : (dotBounds C S D T).Contains
      (Real.cos a * Real.cos b + Real.sin a * Real.sin b) :=
    S33PsiIntervalArithmetic.Interval.contains_add
      (S33PsiIntervalArithmetic.Interval.contains_mul hc hd)
      (S33PsiIntervalArithmetic.Interval.contains_mul hs ht)
  have h0 : 0 ≤ Real.cos a * Real.cos b + Real.sin a * Real.sin b := by
    linarith only [PhaseTriangle.denominator_ge_one ha hwidth]
  fin_cases j
  · exact ⟨hC, hS⟩
  · exact ⟨hD, hT⟩
  · have hCos := PhaseGrid.round_contains (quotient_contains hC hD hJ h0)
    have hSin := PhaseGrid.round_contains (quotient_contains hS hT hJ h0)
    rw [mul_comm (Real.cos a), mul_comm (Real.sin a), ← Real.cos_sub] at hCos hSin
    exact ⟨hCos, hSin⟩

theorem lookup_contains_vertex {problem : Problem} {scalars : Scalars} {k l : ℤ}
    {C S D T : Interval} (hScalars : ScalarEnclosure problem scalars)
    (hCLookup : scalars.phase k = some (C, S)) (hDLookup : scalars.phase l = some (D, T))
    (hkl : k ≤ l) (hwidth : l - k ≤ 2048) (j : Fin 3) :
    let v := PhaseTriangle.vertex (Real.pi * (k : ℝ) / 4096) (Real.pi * (l : ℝ) / 4096) j
    (triangle C S D T j).1.contains v.1 ∧ (triangle C S D T j).2.contains v.2 := by
  have hklR : (k : ℝ) ≤ l := by exact_mod_cast hkl
  have hwidthR : (l : ℝ) - k ≤ 2048 := by exact_mod_cast hwidth
  obtain ⟨hC, hS⟩ := hScalars.2.2.2.2 k C S hCLookup
  obtain ⟨hD, hT⟩ := hScalars.2.2.2.2 l D T hDLookup
  have hOrder := mul_le_mul_of_nonneg_left hklR Real.pi_pos.le
  have hRange := mul_le_mul_of_nonneg_left hwidthR Real.pi_pos.le
  exact contains_vertex (by linarith only [hOrder]) (by linarith only [hRange]) hC hS hD hT j

def phaseEndpoints (p : Basic.Interval × Basic.Interval) : ℚ × ℚ × ℚ × ℚ :=
  (p.1.lo, p.1.hi, p.2.lo, p.2.hi)

private theorem endpoints_injective : Function.Injective phaseEndpoints := by
  rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ ⟨⟨e, f⟩, ⟨g, h⟩⟩ he
  simp only [phaseEndpoints, Prod.mk.injEq] at he
  rcases he with ⟨rfl, rfl, rfl, rfl⟩
  rfl

theorem phase_eq_of_endpoints (k : ℤ) (p : Basic.Interval × Basic.Interval)
    (h : (PhaseGrid.phase k).map phaseEndpoints = some (phaseEndpoints p)) : PhaseGrid.phase k = some p := by
  cases hk : PhaseGrid.phase k with
  | none => simp [hk] at h
  | some q =>
    exact congrArg some (endpoints_injective (Option.some.inj (by simpa only [hk, Option.map_some] using h)))

end Bolza.KYFiniteReplay.PhaseTriangleIntervals

#print axioms Bolza.KYFiniteReplay.PhaseTriangleIntervals.contains_vertex
#print axioms Bolza.KYFiniteReplay.PhaseTriangleIntervals.lookup_contains_vertex
#print axioms Bolza.KYFiniteReplay.PhaseTriangleIntervals.phase_eq_of_endpoints
