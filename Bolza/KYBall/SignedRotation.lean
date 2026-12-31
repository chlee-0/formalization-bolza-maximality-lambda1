/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Mathlib.Data.Real.Basic
public import Mathlib.Algebra.Module.LinearMap.Basic
public import Mathlib.Algebra.Module.Pi
public import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! KY coordinates for the signed rotations. We store the column signs of
the twist (D_P), whose product is one. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.KYBall.SignedRotation

open scoped BigOperators

abbrev Vec := Fin 3 → ℝ

def axis (i : Fin 3) : Vec := Pi.single i 1

theorem sum_smul_axis (x : Vec) : (∑ i, x i • axis i) = x := by
  rw [Fin.sum_univ_three]
  funext j
  fin_cases j <;> norm_num [axis, Pi.single_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]

def parity (p : Equiv.Perm (Fin 3)) : ℝ := ((Equiv.Perm.sign p : ℤ) : ℝ)

theorem parity_sq (p : Equiv.Perm (Fin 3)) : parity p ^ 2 = 1 := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign p) with h | h <;> norm_num [parity, h]

structure Rotation where
  perm : Equiv.Perm (Fin 3)
  twistSign : Fin 3 → ℝ
  twistSign_sq : ∀ i, twistSign i ^ 2 = 1
  twistSign_prod : twistSign 0 * twistSign 1 * twistSign 2 = 1

/-- Column convention: the (i)-th axis goes to the (pi(i))-th axis. -/
def D (g : Rotation) (x : Vec) : Vec :=
  fun j => g.twistSign (g.perm.symm j) * x (g.perm.symm j)

def P (g : Rotation) (x : Vec) : Vec := parity g.perm • D g x

theorem D_axis (g : Rotation) (i : Fin 3) :
    D g (axis i) = g.twistSign i • axis (g.perm i) := by
  funext j
  obtain ⟨k, rfl⟩ := g.perm.surjective j
  by_cases h : i = k
  · subst k
    simp [D, axis, Pi.single_apply, Pi.smul_apply, smul_eq_mul]
  · simp [D, axis, Pi.single_apply, Pi.smul_apply, smul_eq_mul, g.perm.injective.eq_iff, h, Ne.symm h]

/-- The half turn fixing axis (i). -/
def evenFlip (i : Fin 3) : Rotation where
  perm := Equiv.refl _
  twistSign j := if i = j then 1 else -1
  twistSign_sq j := by split <;> norm_num
  twistSign_prod := by fin_cases i <;> norm_num

/-- Every underlying permutation occurs, with all twisted column signs (+1). -/
def permRotation (p : Equiv.Perm (Fin 3)) : Rotation where
  perm := p
  twistSign := fun _ => 1
  twistSign_sq := by simp
  twistSign_prod := by simp

private theorem odd_sign_on_repeat (i j k : Fin 3) (h : ¬ (i ≠ j ∧ i ≠ k ∧ j ≠ k)) :
    ∃ a : Fin 3,
      (evenFlip a).twistSign i * (evenFlip a).twistSign j * (evenFlip a).twistSign k = -1 := by
  suffices hsign :
      (evenFlip 0).twistSign i * (evenFlip 0).twistSign j * (evenFlip 0).twistSign k = -1 ∨
      (evenFlip 1).twistSign i * (evenFlip 1).twistSign j * (evenFlip 1).twistSign k = -1 by
    exact hsign.elim (fun h0 => ⟨0, h0⟩) (fun h1 => ⟨1, h1⟩)
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    norm_num at h <;> norm_num [evenFlip]

private theorem vanishes_on_repeat (A : Fin 3 → Fin 3 → Fin 3 → ℝ)
    (hflip : ∀ a i j k, A i j k =
      (evenFlip a).twistSign i * (evenFlip a).twistSign j * (evenFlip a).twistSign k * A i j k)
    (i j k : Fin 3) (h : ¬ (i ≠ j ∧ i ≠ k ∧ j ≠ k)) : A i j k = 0 := by
  obtain ⟨a, ha⟩ := odd_sign_on_repeat i j k h
  have he := hflip a i j k
  rw [ha, neg_one_mul] at he
  linarith only [he]

private theorem distinct_orbit (i j k : Fin 3) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ∃ p : Equiv.Perm (Fin 3), p 0 = i ∧ p 1 = j ∧ p 2 = k := by
  let v : Fin 3 → Fin 3 := ![i, j, k]
  have hv : Function.Injective v := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [v, Ne.symm hij, Ne.symm hik, Ne.symm hjk]
  exact ⟨Equiv.ofBijective v ((Fintype.bijective_iff_injective_and_card v).mpr ⟨hv, rfl⟩),
    rfl, rfl, rfl⟩

/-- Two even sign changes kill repeated-index coefficients. Permutation
invariance identifies all coefficients on ordered distinct triples. -/
theorem distinct_coefficients (A : Fin 3 → Fin 3 → Fin 3 → ℝ)
    (hflip : ∀ a i j k, A i j k =
      (evenFlip a).twistSign i * (evenFlip a).twistSign j * (evenFlip a).twistSign k * A i j k)
    (hperm : ∀ (p : Equiv.Perm (Fin 3)) i j k, A (p i) (p j) (p k) = A i j k)
    (i j k : Fin 3) :
    A i j k = if i ≠ j ∧ i ≠ k ∧ j ≠ k then A 0 1 2 else 0 := by
  split
  · rename_i h
    obtain ⟨p, h0, h1, h2⟩ := distinct_orbit i j k h.1 h.2.1 h.2.2
    simpa [h0, h1, h2] using hperm p 0 1 2
  · rename_i h
    exact vanishes_on_repeat A hflip i j k h

end Bolza.KYBall.SignedRotation
