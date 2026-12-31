/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Mathlib.GroupTheory.Perm.Cycle.Basic

@[expose] public section
set_option autoImplicit false

namespace Bolza.TorusTwoHoledCutCycleTransport

variable {A B : Type*} {s : Equiv.Perm A} {t : Equiv.Perm B}

/-- A map intertwining the steps takes each finite permutation orbit into
one orbit of the target permutation. -/
theorem sameCycle_map [Finite A] {g : A → B}
    (hg : ∀ x, g (s x) = t (g x)) {x y : A} (h : s.SameCycle x y) :
    t.SameCycle (g x) (g y) := by
  obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
  have hpow (k : ℕ) : g ((s ^ k) x) = (t ^ k) (g x) := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hg, ih]
  exact ⟨(n : ℤ), by rw [zpow_natCast, ← hpow, hn]⟩

/-- If the label is constant along each step, it is constant on the orbit. -/
theorem label_eq_of_sameCycle [Finite A] {label : A → B}
    (hlabel : ∀ x, label (s x) = label x) {x y : A} (h : s.SameCycle x y) :
    label x = label y := by
  have he : (1 : Equiv.Perm B).SameCycle (label x) (label y) :=
    sameCycle_map (t := 1) hlabel h
  exact Equiv.Perm.sameCycle_one.mp he

end Bolza.TorusTwoHoledCutCycleTransport
