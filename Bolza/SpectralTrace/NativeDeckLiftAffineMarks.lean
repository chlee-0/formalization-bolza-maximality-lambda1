/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.BranchProjection
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! An affine permutation of the five finite marks is a fourth-root rotation. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.SpectralTrace.NativeDeckLiftAffineMarks

open Complex Set
open scoped BigOperators

def finiteMarks : Finset ℂ := {0, 1, -1, I, -I}

theorem mem_finiteMarks_iff (z : ℂ) :
    z ∈ finiteMarks ↔ z = 0 ∨ z ^ 4 = 1 := by
  rw [BranchProjection.fourth_roots]
  simp only [finiteMarks, Finset.mem_insert, Finset.mem_singleton]

theorem sum_finiteMarks : ∑ z ∈ finiteMarks, z = 0 := by
  classical
  have h0 : (0 : ℂ) ∉ ({1, -1, I, -I} : Finset ℂ) := by
    norm_num [Complex.ext_iff]
  have h1 : (1 : ℂ) ∉ ({-1, I, -I} : Finset ℂ) := by
    norm_num [Complex.ext_iff]
  have hm : (-1 : ℂ) ∉ ({I, -I} : Finset ℂ) := by
    norm_num [Complex.ext_iff]
  have hi : (I : ℂ) ∉ ({-I} : Finset ℂ) := by
    norm_num [Complex.ext_iff]
  rw [finiteMarks, Finset.sum_insert h0, Finset.sum_insert h1,
    Finset.sum_insert hm, Finset.sum_insert hi, Finset.sum_singleton]
  ring

theorem affine_of_mapsTo_finiteMarks {a b : ℂ} (ha : a ≠ 0)
    (h : ∀ z ∈ finiteMarks, a * z + b ∈ finiteMarks) : b = 0 ∧ a ^ 4 = 1 := by
  classical
  let f (z : ℂ) := a * z + b
  have hi : Function.Injective f := fun _ _ he =>
    mul_left_cancel₀ ha (add_right_cancel he)
  have himage : finiteMarks.image f = finiteMarks := by
    apply Finset.eq_of_subset_of_card_le
    · intro p hp
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hp
      exact h z hz
    · rw [Finset.card_image_of_injective _ hi]
  have hsum := congrArg (fun s : Finset ℂ => ∑ z ∈ s, z) himage
  rw [Finset.sum_image (fun _ _ _ _ he => hi he), sum_finiteMarks] at hsum
  change ∑ z ∈ finiteMarks, (a * z + b) = 0 at hsum
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_finiteMarks, mul_zero, zero_add,
    Finset.sum_const, nsmul_eq_mul] at hsum
  have hn : (finiteMarks.card : ℂ) ≠ 0 := by
    exact Nat.cast_ne_zero.mpr (Finset.card_ne_zero_of_mem ((mem_finiteMarks_iff 0).mpr (Or.inl rfl)))
  have hb := (mul_eq_zero.mp hsum).resolve_left hn
  have hm := h 1 ((mem_finiteMarks_iff 1).mpr (Or.inr (by simp)))
  rw [mul_one, hb, add_zero, mem_finiteMarks_iff] at hm
  exact ⟨hb, hm.resolve_left ha⟩

end Bolza.SpectralTrace.NativeDeckLiftAffineMarks
