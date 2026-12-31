/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Mathlib.Algebra.Group.End
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FinCases

/-! Finite signed coordinate labels and their generators. -/

@[expose] public section
set_option autoImplicit false

namespace Bolza.ThinPartCoordinateChambers

/-- Actual coordinate permutations and independent signs, not a supplied group-cardinality predicate. -/
abbrev Label := Equiv.Perm (Fin 3) × (Fin 3 → Bool)

end Bolza.ThinPartCoordinateChambers

namespace Bolza.NativeChamberLabels

open ThinPartCoordinateChambers (Label)

/-- Label product: `motion (mul g k) = motion g ∘ motion k`. -/
def mul (g k : Label) : Label := (g.1.trans k.1, fun i => xor (g.2 i) (k.2 (g.1 i)))

/-- The cycle `0 ↦ 2, 1 ↦ 0, 2 ↦ 1` of `Octahedral.cycle`. -/
def cyc : Equiv.Perm (Fin 3) where
  toFun := ![2, 0, 1]
  invFun := ![1, 2, 0]
  left_inv := by intro x; fin_cases x <;> rfl
  right_inv := by intro x; fin_cases x <;> rfl

/-- The transposition of the indices 1 and 2. -/
def swp : Equiv.Perm (Fin 3) where
  toFun := ![0, 2, 1]
  invFun := ![0, 2, 1]
  left_inv := by intro x; fin_cases x <;> rfl
  right_inv := by intro x; fin_cases x <;> rfl

def diag (e : Fin 3 → Bool) : Label := (1, e)
def perm (σ : Equiv.Perm (Fin 3)) : Label := (σ, fun _ => false)

/-- `Octahedral.turnX`: actual reciprocal. -/
def LX : Label := diag ![true, false, true]
/-- `Octahedral.turnZ`: actual negation. -/
def LZ : Label := diag ![false, true, true]
/-- `(v₀, v₁, −v₂)`: actual antiholomorphic reflection. -/
def LR : Label := diag ![false, false, true]
/-- `Octahedral.cycle`: actual cycle. -/
def LC : Label := perm cyc
/-- `(v₀, −v₂, v₁)`: actual quarter turn. -/
def LQ : Label := (swp, ![false, true, false])

end Bolza.NativeChamberLabels
