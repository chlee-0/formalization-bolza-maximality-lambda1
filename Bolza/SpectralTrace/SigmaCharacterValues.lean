/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.SpectralTrace.SigmaCharacterMatrices
public import Bolza.SpectralTrace.SigmaCharacterConjugacy
public import Bolza.SpectralTrace.SigmaCapClassesElliptic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! Character values at the cone generators and their powers. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.SpectralTrace.SigmaCharacterValues

open TauCeti GeneratorTransport
open R2EOctagonBelyiSide.NormalizedMap (Normalization octagonQuotient)
open R2FMetricTransport.Base (BiholomorphicComparison)
open BolzaTriangleGeometryIndex
open BolzaTriangleGeometryQuotient (centralTurn)
open SigmaCapClassesElliptic
open SigmaCharacter SigmaCharacterBasis SigmaCharacterConjugacy SigmaCharacterMatrices
open scoped Matrix

local notation "T" => TriangleGroup 2 3 4
local notation "X" => TriangleGroup.x 2 3 4
local notation "Y" => TriangleGroup.y 2 3 4
local notation "Z" => TriangleGroup.z 2 3 4

variable {N : Normalization} (B : BiholomorphicComparison (octagonQuotient N))

private def valHom : Matrix.unitaryGroup (Fin 3) ℂ →* Matrix (Fin 3) (Fin 3) ℂ where
  toFun U := U.val
  map_one' := rfl
  map_mul' _ _ := rfl

/-- The complex character before pullback to the hyperbolic triangle group. -/
def char (g : T) : ℂ := Matrix.trace (sigmaOctahedral B g).val

private theorem char_conj {g h : T} (he : IsConj g h) : char B g = char B h := by
  obtain ⟨a, rfl⟩ := isConj_iff.mp he
  have hcancel : (sigmaOctahedral B a⁻¹).val * (sigmaOctahedral B a).val = 1 := by
    rw [← Matrix.UnitaryGroup.mul_val, ← map_mul, inv_mul_cancel, map_one, Matrix.UnitaryGroup.one_val]
  unfold char
  rw [map_mul, map_mul, Matrix.UnitaryGroup.mul_val, Matrix.UnitaryGroup.mul_val,
    Matrix.trace_mul_comm, ← Matrix.mul_assoc, hcancel, Matrix.one_mul]

private theorem char_one : char B 1 = 3 := by
  simp [char, Matrix.trace_one]

private theorem char_pow_of_matrix {g : T} {A : Matrix (Fin 3) (Fin 3) ℂ}
    (h : (sigmaOctahedral B g).val = A) (n : ℕ) :
    char B (g ^ n) = Matrix.trace (A ^ n) := by
  change Matrix.trace ((valHom.comp (sigmaOctahedral B)) (g ^ n)) = _
  rw [map_pow]
  exact congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ => Matrix.trace (M ^ n)) h

/-- Values on the reduced transposition, three-cycle and four-cycle, in that order. -/
theorem reduced_trace_table :
    char B X = 1 ∧ (char B Y = 0 ∧ char B (Y ^ 2) = 0) ∧
      (char B Z = -1 ∧ char B (Z ^ 2) = -1 ∧ char B (Z ^ 3) = -1) := by
  obtain ⟨lift, q, hlift, hq, hq₄⟩ := NativeDeckLift.exists_native_lifts B
  let u := reduceDeck q⁻¹
  let v := reduceDeck (lift .cycle)⁻¹
  let r := reduceDeck (lift .reciprocal)⁻¹
  have hu := quarter_entry B q hq
  have hv := cycle_entry B (lift .cycle) (hlift .cycle)
  have hr := reciprocal_entry B (lift .reciprocal) (hlift .reciprocal)
  have huTrace (n : ℕ) : char B (u ^ n) = Matrix.trace (quarterMatrix ^ n) :=
    char_pow_of_matrix B hu n
  have hu₄ : u ^ 4 = 1 := by
    change reduceDeck q⁻¹ ^ 4 = 1
    rw [← map_pow, inv_pow, hq₄, map_inv, reduceDeck_centralTurn, inv_one]
  have hu₂ : u ^ 2 ≠ 1 := by
    intro he
    have h := huTrace 2
    rw [he, char_one B, quarterTrace.2.1] at h
    norm_num at h
  have hz := conj_z hu₄ hu₂
  have hZ : char B Z = -1 ∧ char B (Z ^ 2) = -1 ∧ char B (Z ^ 3) = -1 := by
    refine ⟨?_, ?_, ?_⟩
    · rw [← pow_one Z, char_conj B (hz.pow 1), huTrace, quarterTrace.1]
    · rw [char_conj B (hz.pow 2), huTrace, quarterTrace.2.1]
    · rw [char_conj B (hz.pow 3), huTrace, quarterTrace.2.2]
  have hv₄ : v ^ 4 ≠ 1 := by
    intro he
    have h := congrArg (axisPerm B) he
    rw [map_pow, map_one, cycle_axis B (lift .cycle) (hlift .cycle)] at h
    exact (by decide +kernel : (NativeTraceCovariance.axes .cycle) ^ 4 ≠ 1) h
  have hy := conj_y hv₄
  have hvTrace (n : ℕ) : char B (v ^ n) = Matrix.trace (cycleMatrix ^ n) :=
    char_pow_of_matrix B hv n
  have hY : char B Y = 0 ∧ char B (Y ^ 2) = 0 := by
    constructor
    · rw [← pow_one Y, char_conj B (hy.pow 1), hvTrace, cycleTrace.1]
    · rw [char_conj B (hy.pow 2), hvTrace, cycleTrace.2]
  have hur : char B (u * r) = 1 := by
    change Matrix.trace (sigmaOctahedral B (u * r)).val = 1
    rw [map_mul, Matrix.UnitaryGroup.mul_val,
      show (sigmaOctahedral B u).val = quarterMatrix from hu,
      show (sigmaOctahedral B r).val = reciprocalMatrix from hr, halfTurnTrace]
  refine ⟨?_, hY, hZ⟩
  rcases conj_cases (u * r) with h | h | h | h | h
  · rw [h, char_one B] at hur
    norm_num at hur
  · exact (char_conj B h).trans hur
  · rw [← char_conj B h, hY.1] at hur
    norm_num at hur
  · rw [← char_conj B h, hZ.1] at hur
    norm_num at hur
  · rw [← char_conj B h, hZ.2.1] at hur
    norm_num at hur

private theorem inv_as_power {G : Type*} [Group G] (g : G) (n : ℕ) (h : g ^ (n + 1) = 1) :
    g⁻¹ = g ^ n :=
  (eq_inv_of_mul_eq_one_left (show g ^ n * g = 1 by rwa [← pow_succ])).symm

private theorem trace_cone_two_of :
    Matrix.trace (sigmaCharOf B (coneRotation 2)).val = 1 := by
  have hx : nativeReduction (coneRotation 2) = X⁻¹ :=
    (nativeReduction_apply _).trans reduction_Z
  change char B (nativeReduction (coneRotation 2)) = 1
  rw [hx, inv_as_power X 1 (TriangleGroup.x_pow 2 3 4), pow_one]
  exact (reduced_trace_table B).1

private theorem trace_cone_three_of (n : Fin 2) :
    Matrix.trace (sigmaCharOf B (coneRotation 1 ^ (n.val + 1))).val = 0 := by
  have hy : nativeReduction (coneRotation 1) = Y⁻¹ :=
    (nativeReduction_apply _).trans reduction_Y
  change char B (nativeReduction (coneRotation 1 ^ (n.val + 1))) = 0
  rw [map_pow, hy]
  have hy' := inv_as_power Y 2 (TriangleGroup.y_pow 2 3 4)
  fin_cases n
  · change char B (Y⁻¹ ^ 1) = 0
    rw [pow_one, hy']
    exact (reduced_trace_table B).2.1.2
  · change char B (Y⁻¹ ^ 2) = 0
    rw [inv_pow, ← hy', inv_inv]
    exact (reduced_trace_table B).2.1.1

private theorem trace_cone_eight_of (n : Fin 8) :
    Matrix.trace (sigmaCharOf B (coneRotation 0 ^ n.val)).val =
      if n = 0 ∨ n = 4 then 3 else -1 := by
  have hz : nativeReduction (coneRotation 0) = Z⁻¹ :=
    (nativeReduction_apply _).trans reduction_X
  change char B (nativeReduction (coneRotation 0 ^ n.val)) = _
  rw [map_pow, hz, inv_as_power Z 3 (TriangleGroup.z_pow 2 3 4), ← pow_mul]
  have hpow (k : ℕ) : Z ^ k = Z ^ (k % 4) := by
    calc
      _ = Z ^ (k % 4 + 4 * (k / 4)) := congrArg (Z ^ ·) (Nat.mod_add_div k 4).symm
      _ = _ := by rw [pow_add, pow_mul, TriangleGroup.z_pow, one_pow, mul_one]
  rw [hpow]
  have ht := (reduced_trace_table B).2.2
  fin_cases n <;> norm_num [char_one B, ht.1, ht.2.1, ht.2.2]

theorem trace_cone_two : Matrix.trace (sigmaChar (coneRotation 2)).val = 1 :=
  trace_cone_two_of _

theorem trace_cone_three (n : Fin 2) :
    Matrix.trace (sigmaChar (coneRotation 1 ^ (n.val + 1))).val = 0 :=
  trace_cone_three_of _ n

theorem trace_cone_eight (n : Fin 8) :
    Matrix.trace (sigmaChar (coneRotation 0 ^ n.val)).val =
      if n = 0 ∨ n = 4 then 3 else -1 :=
  trace_cone_eight_of _ n

end Bolza.SpectralTrace.SigmaCharacterValues
