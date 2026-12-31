/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.SpectralTrace.ShortDisplacementWord

open Polynomial

/-- A letter selects either the midpoint half-turn or the centre rotation. -/
def word {G : Type*} [Monoid G] (A B : G) : List Bool → G
  | [] => 1
  | k :: w => word A B w * (if k then B else A)

theorem word_append {G : Type*} [Monoid G] (A B : G) (v w : List Bool) :
    word A B (v ++ w) = word A B w * word A B v := by
  induction v with
  | nil => simp [word]
  | cons k v ih => simp [word, ih, mul_assoc]

theorem map_word {G H : Type*} [Monoid G] [Monoid H] (f : G →* H)
    (A B : G) (w : List Bool) : f (word A B w) = word (f A) (f B) w := by
  induction w with
  | nil => simp [word]
  | cons k w ih => cases k <;> simp [word, ih]

abbrev Mat (K : Type*) := Matrix (Fin 2) (Fin 2) K

/-- Both matrix models use the same trace and multiplication identities. -/
structure Model (K : Type*) [CommRing K] where
  s : K
  x : K
  A : Mat K
  B : Mat K
  x_sq : x * x = 2 + s
  AA : A * A = -1
  BB : B * B = x • B - 1
  BA : B * A = 1 + x • A - A * B
  traceA : Matrix.trace A = 0
  traceB : Matrix.trace B = x
  traceAB : Matrix.trace (A * B) = 1

section Relations
variable {K : Type*} [CommRing K]

private theorem square_matrix (A : Mat K) :
    A * A = Matrix.trace A • A - A.det • (1 : Mat K) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.trace_fin_two, Matrix.det_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_fin_two] <;> ring

private theorem swap_matrix (A B : Mat K) (ha : Matrix.trace A = 0)
    (hab : Matrix.trace (A * B) = 1) :
    B * A = 1 + Matrix.trace B • A - A * B := by
  rw [Matrix.trace_fin_two] at ha
  have hd : A 1 1 = - A 0 0 := by
    calc
      A 1 1 = (A 0 0 + A 1 1) - A 0 0 := by ring
      _ = _ := by rw [ha, zero_sub]
  simp only [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two] at hab
  rw [hd] at hab
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_fin_two, hd] <;>
      first | (ring; done) | linear_combination hab

/-- Construct a model from the determinant and the three generator traces. -/
def modelOfTraces (s x : K) (A B : Mat K) (hx : x * x = 2 + s)
    (hA : A.det = 1) (hB : B.det = 1)
    (ha : Matrix.trace A = 0) (hb : Matrix.trace B = x)
    (hab : Matrix.trace (A * B) = 1) : Model K where
  s := s
  x := x
  A := A
  B := B
  x_sq := hx
  AA := by rw [square_matrix, ha, hA, zero_smul, one_smul, zero_sub]
  BB := by rw [square_matrix, hb, hB, one_smul]
  BA := by rw [swap_matrix A B ha hab, hb]
  traceA := ha
  traceB := hb
  traceAB := hab

private theorem ABA (m : Model K) :
    (m.A * m.B) * m.A = m.A - m.x • (1 : Mat K) + m.B := by
  rw [mul_assoc, m.BA, mul_sub, mul_add, mul_one, Matrix.mul_smul,
    ← mul_assoc, m.AA, smul_neg, neg_mul, one_mul]
  abel

private theorem ABB (m : Model K) :
    (m.A * m.B) * m.B = m.x • (m.A * m.B) - m.A := by
  rw [mul_assoc, m.BB, mul_sub, Matrix.mul_smul, mul_one]

end Relations

/-- The same four integral polynomials are evaluated in both matrix models.
The parity records which basis vectors carry one extra factor of the trace of the rotation. -/
structure Coordinates where
  odd : Bool
  i : ℤ[X]
  a : ℤ[X]
  b : ℤ[X]
  ab : ℤ[X]

def step (k : Bool) (q : Coordinates) : Coordinates :=
  let t : ℤ[X] := 2 + X
  match q.odd, k with
  | false, false => ⟨true, -q.a + q.b - q.ab, q.i + t * q.b + q.ab, q.ab, -q.b⟩
  | false, true => ⟨true, -q.b, -q.ab, q.i + t * q.b, q.a + q.ab⟩
  | true, false => ⟨false, -q.a + q.b - t * q.ab, q.i + q.b + q.ab, q.ab, -q.b⟩
  | true, true => ⟨false, -q.b, -q.ab, q.i + q.b, q.a + t * q.ab⟩

def coordinates : List Bool → Coordinates
  | [] => ⟨false, 1, 0, 0, 0⟩
  | k :: w => step k (coordinates w)

def evaluate {K : Type*} [CommRing K] (s : K) : ℤ[X] →+* K :=
  eval₂RingHom (Int.castRingHom K) s

@[simp] theorem evaluate_X {K : Type*} [CommRing K] (s : K) :
    evaluate s X = s := by simp [evaluate]

@[simp] theorem evaluate_C {K : Type*} [CommRing K] (s : K) (a : ℤ) :
    evaluate s (C a) = (a : K) := by simp [evaluate]

def interpret {K : Type*} [CommRing K] (m : Model K) (q : Coordinates) : Mat K :=
  let e := evaluate m.s
  if q.odd then
    (m.x * e q.i) • 1 + e q.a • m.A + e q.b • m.B + (m.x * e q.ab) • (m.A * m.B)
  else
    e q.i • 1 + (m.x * e q.a) • m.A + (m.x * e q.b) • m.B + e q.ab • (m.A * m.B)

private theorem interpret_step {K : Type*} [CommRing K] (m : Model K) (q : Coordinates)
    (k : Bool) :
    interpret m (step k q) = interpret m q * (if k then m.B else m.A) := by
  obtain ⟨odd, i, a, b, ab⟩ := q
  cases odd <;> cases k <;>
    simp [step, interpret, map_ofNat, add_mul, Matrix.smul_mul, m.AA, m.BB, m.BA, ABA, ABB,
      smul_add, smul_sub, smul_neg, smul_smul, ← m.x_sq] <;>
    ext j k <;>
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply,
      smul_eq_mul] <;>
    ring_nf <;>
    rw [show m.x ^ 2 = 2 + m.s by simpa only [pow_two] using m.x_sq] <;>
    ring

theorem word_eq_interpret {K : Type*} [CommRing K] (m : Model K) (w : List Bool) :
    word m.A m.B w = interpret m (coordinates w) := by
  induction w with
  | nil => simp [word, interpret, coordinates]
  | cons k w ih =>
    change word m.A m.B w * (if k then m.B else m.A) =
      interpret m (step k (coordinates w))
    rw [interpret_step m (coordinates w) k, ih]

/-- The trace is either an integral polynomial in the quadratic generator or
the rotation trace times such a polynomial. -/
def tracePolynomial (q : Coordinates) : ℤ[X] :=
  if q.odd then 2 * q.i + q.b + q.ab else 2 * q.i + (2 + X) * q.b + q.ab

theorem word_trace {K : Type*} [CommRing K] (m : Model K) (w : List Bool) :
    Matrix.trace (word m.A m.B w) =
      (if (coordinates w).odd then m.x else 1) *
        evaluate m.s (tracePolynomial (coordinates w)) := by
  rw [word_eq_interpret]
  generalize coordinates w = q
  cases h : q.odd <;>
    simp [interpret, tracePolynomial, h, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one,
      Fintype.card_fin, map_ofNat, m.traceA, m.traceB, m.traceAB, smul_eq_mul, ← m.x_sq] <;>
    ring_nf <;>
    rw [show m.x ^ 2 = 2 + m.s by simpa only [pow_two] using m.x_sq] <;>
    ring

end Bolza.SpectralTrace.ShortDisplacementWord
