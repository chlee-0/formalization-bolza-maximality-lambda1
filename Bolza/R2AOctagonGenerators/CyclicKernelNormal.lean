/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.R2AOctagonGenerators.CyclicKernelBase
public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic

/-! Conjugation by the two generators preserves the subgroup. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.R2AOctagonGenerators.CyclicKernelNormal

universe u

variable {G : Type u} [Group G]

open Bolza.R2AOctagonGenerators.CyclicKernelBase

private theorem side_add_four (r h : G) (hr : r ^ 8 = 1) (hh : h ^ 2 = 1) (j : ℤ) :
    side r h (j + 4) = (side r h j)⁻¹ := by
  have hr4 : r ^ 4 * r ^ 4 = 1 := by rw [← pow_add]; exact hr
  have hi4 : (r ^ 4)⁻¹ = r ^ 4 := inv_eq_of_mul_eq_one_right hr4
  have hih : h⁻¹ = h := inv_eq_of_mul_eq_one_right (by simpa only [pow_two] using hh)
  rw [add_comm j 4]
  have hz4 : r ^ (4 : ℤ) = r ^ (4 : ℕ) := zpow_natCast r 4
  simp only [side, zpow_add, hz4, mul_inv_rev, hi4, hih, inv_inv, mul_assoc]
  rw [← mul_assoc (r ^ 4) (r ^ 4) (r ^ j), hr4, one_mul]

private theorem side_mem_of_nonneg_lt_four (r h : G) (j : ℤ) (hj0 : 0 ≤ j) (hj4 : j < 4) :
    side r h j ∈ cyclicSides r h := by
  apply Subgroup.subset_closure
  exact ⟨⟨j.toNat, by omega⟩, congrArg (side r h) (Int.toNat_of_nonneg hj0)⟩

private theorem side_mem_cyclicSides (r h : G) (hr : r ^ 8 = 1) (hh : h ^ 2 = 1) (j : ℤ) :
    side r h j ∈ cyclicSides r h := by
  have hz : r ^ (8 : ℤ) = 1 := (zpow_natCast r 8).trans hr
  have he : r ^ j = r ^ (j % 8) := calc
    r ^ j = r ^ (j % 8 + 8 * (j / 8)) := congrArg (fun n : ℤ => r ^ n) (by omega)
    _ = r ^ (j % 8) := by rw [zpow_add, zpow_mul, hz, one_zpow, mul_one]
  rw [show side r h j = side r h (j % 8) by simp only [side, he]]
  by_cases hj : j % 8 < 4
  · exact side_mem_of_nonneg_lt_four r h _ (by omega) hj
  · rw [show j % 8 = (j % 8 - 4) + 4 by omega, side_add_four r h hr hh]
    exact (cyclicSides r h).inv_mem (side_mem_of_nonneg_lt_four r h _ (by omega) (by omega))

private theorem conjugate_side (r h : G) (j k : ℤ) :
    (r ^ k)⁻¹ * side r h j * r ^ k = side r h (j + k) := by
  simp only [side, zpow_add, mul_inv_rev, mul_assoc]

theorem cyclicSides_normal (r h : G) (hr : r ^ 8 = 1) (hh : h ^ 2 = 1)
    (hgen : Subgroup.closure ({r, h} : Set G) = ⊤) : (cyclicSides r h).Normal := by
  have hp : Subgroup.zpowers r ≤ Subgroup.normalizer (cyclicSides r h) := by
    apply Subgroup.le_normalizer_closure_iff.mpr
    intro g hg x hx
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hg
    obtain ⟨j, rfl⟩ := hx
    have hs := side_mem_cyclicSides r h hr hh ((j.val : ℤ) + -k)
    rw [← conjugate_side, zpow_neg, inv_inv] at hs
    exact hs
  apply Subgroup.normalizer_eq_top_iff.mp
  apply top_unique
  rw [← hgen]
  apply (Subgroup.closure_le _).mpr
  intro x hx
  rw [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with hx | hx
  · subst x
    exact hp (Subgroup.mem_zpowers r)
  · subst x
    let N : Subgroup G := Subgroup.normalizer (cyclicSides r h : Set G)
    have hr4 : r ^ (4 : ℕ) ∈ N :=
      hp ((Subgroup.zpowers r).pow_mem (Subgroup.mem_zpowers r) 4)
    have hd : h * r ^ (4 : ℕ) ∈ N :=
      Subgroup.le_normalizer (H := cyclicSides r h) (d_mem r h)
    have hmul : (h * r ^ (4 : ℕ)) * r ^ (4 : ℕ) ∈ N :=
      N.mul_mem (x := h * r ^ (4 : ℕ)) (y := r ^ (4 : ℕ)) hd hr4
    exact Eq.mpr (congrArg (fun y : G => y ∈ N) (h_eq_side_mul r h hr)) hmul

end Bolza.R2AOctagonGenerators.CyclicKernelNormal
