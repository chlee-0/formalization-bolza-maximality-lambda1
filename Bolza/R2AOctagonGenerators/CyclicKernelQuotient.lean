/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.R2AOctagonGenerators.CyclicKernelBase
public import Mathlib.GroupTheory.QuotientGroup.Defs
public import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
public import Mathlib.Data.ZMod.Basic

/-! The cyclic quotient argument, given normality. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.R2AOctagonGenerators.CyclicKernelQuotient

universe u

variable {G : Type u} [Group G]

open Bolza.R2AOctagonGenerators.CyclicKernelBase

private theorem cyclicSides_le_ker (r h : G) (χ : G →* Multiplicative (ZMod 8))
    (hχr : χ r = Multiplicative.ofAdd 1) (hχh : χ h = Multiplicative.ofAdd 4) :
    cyclicSides r h ≤ χ.ker := by
  have hd : χ (h * r ^ 4) = 1 := by
    rw [map_mul, map_pow, hχr, hχh] <;> decide +kernel
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨j, rfl⟩
  change side r h (j.val : ℤ) ∈ χ.ker
  apply (MonoidHom.mem_ker (f := χ)).mpr
  rw [side, map_mul, map_mul, hd, mul_one, map_inv, inv_mul_cancel]

private theorem quotient_is_power (r h : G) (hr : r ^ 8 = 1)
    (hgen : Subgroup.closure ({r, h} : Set G) = ⊤)
    [(cyclicSides r h).Normal] (x : G) :
    ∃ n : ℤ, (QuotientGroup.mk' (cyclicSides r h) r) ^ n =
      QuotientGroup.mk' (cyclicSides r h) x := by
  let q := QuotientGroup.mk' (cyclicSides r h)
  have hd : q (h * r ^ 4) = 1 :=
    (QuotientGroup.eq_one_iff (N := cyclicSides r h) _).mpr (d_mem r h)
  have hq : q h = q r ^ 4 := calc
    q h = q ((h * r ^ 4) * r ^ 4) := congrArg q (h_eq_side_mul r h hr)
    _ = q r ^ 4 := by rw [map_mul, hd, one_mul, map_pow]
  apply Subgroup.mem_zpowers_iff.mp
  have hle : Subgroup.closure ({r, h} : Set G) ≤ (Subgroup.zpowers (q r)).comap q := by
    apply (Subgroup.closure_le _).mpr
    intro g hg
    rw [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
    rcases hg with hg | hg
    · subst g
      exact Subgroup.mem_zpowers (q r)
    · subst g
      change q h ∈ Subgroup.zpowers (q r)
      rw [hq]
      exact (Subgroup.zpowers (q r)).pow_mem (Subgroup.mem_zpowers (q r)) 4
  change x ∈ (Subgroup.zpowers (q r)).comap q
  apply hle
  rw [hgen]
  exact Subgroup.mem_top x

private theorem ofAdd_one_zpow_eq_one {n : ℤ}
    (hn : Multiplicative.ofAdd (1 : ZMod 8) ^ n = 1) : (8 : ℤ) ∣ n := by
  apply (CharP.intCast_eq_zero_iff (ZMod 8) 8 n).mp
  simpa only [toAdd_zpow, toAdd_ofAdd, toAdd_one,
    zsmul_eq_mul, mul_one] using congrArg Multiplicative.toAdd hn

/-- The character descends to the quotient and detects each nontrivial power of the image of `r`. -/
theorem cyclicSides_eq_ker_of_normal (r h : G) (hgen : Subgroup.closure ({r, h} : Set G) = ⊤)
    (hr : r ^ 8 = 1) [(cyclicSides r h).Normal]
    (χ : G →* Multiplicative (ZMod 8))
    (hχr : χ r = Multiplicative.ofAdd 1) (hχh : χ h = Multiplicative.ofAdd 4) :
    cyclicSides r h = χ.ker := by
  have hL := cyclicSides_le_ker r h χ hχr hχh
  refine le_antisymm hL ?_
  intro x hx
  let q := QuotientGroup.mk' (cyclicSides r h)
  obtain ⟨n, hn⟩ := quotient_is_power r h hr hgen x
  change q r ^ n = q x at hn
  have hχ : Multiplicative.ofAdd (1 : ZMod 8) ^ n = 1 := by
    simpa only [q, map_zpow, QuotientGroup.mk'_apply, QuotientGroup.lift_mk, hχr,
      MonoidHom.mem_ker.mp hx] using congrArg (QuotientGroup.lift (cyclicSides r h) χ hL) hn
  obtain ⟨k, rfl⟩ := ofAdd_one_zpow_eq_one hχ
  have hqr : q r ^ (8 : ℤ) = 1 := by
    rw [show q r ^ (8 : ℤ) = q r ^ (8 : ℕ) from zpow_natCast (q r) 8, ← map_pow, hr, map_one]
  apply (QuotientGroup.eq_one_iff (N := cyclicSides r h) x).mp
  change q x = 1
  rw [← hn, zpow_mul, hqr, one_zpow]

end Bolza.R2AOctagonGenerators.CyclicKernelQuotient
