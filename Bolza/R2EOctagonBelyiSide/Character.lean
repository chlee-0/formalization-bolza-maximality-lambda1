/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.R2EOctagonBelyiSide.Points
public import Bolza.R2EOctagonBelyiSide.OctagonTopology
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Tactic.NormNum

/-! Recover the cyclic quotient of the actual normalized action from freeness at its center. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.R2EOctagonBelyiSide.Character

open scoped UpperHalfPlane
open Bolza.R2AOctagonGenerators
open Bolza.R2EOctagonBelyiSide.Action
open Bolza.R2EOctagonBelyiSide.Points
open Bolza.R2EOctagonBelyiSide.OctagonTopology

abbrev cyclicSides : Subgroup triangleGroup := CyclicKernel.cyclicSides r h

instance sidesNormal : cyclicSides.Normal :=
  CyclicKernelNormal.cyclicSides_normal r h r_pow_eight h_pow_two generated

theorem mem_sides_iff (g : triangleGroup) :
    g ∈ cyclicSides ↔ (g : ℍ ≃ᵢ ℍ) ∈ octagonGroup := by
  rw [← sides_map]
  constructor
  · exact fun hg => ⟨g, hg, rfl⟩
  · rintro ⟨k, hk, he⟩
    exact (Subtype.ext he : k = g) ▸ hk

abbrev q : triangleGroup →* (triangleGroup ⧸ cyclicSides) :=
  QuotientGroup.mk' cyclicSides

theorem q_halfTurn : q h = q r ^ 4 := by
  have hd : q (h * r ^ 4) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr (CyclicKernelBase.d_mem r h)
  rw [CyclicKernelBase.h_eq_side_mul r h r_pow_eight, map_mul, hd, one_mul, map_pow]

theorem q_generator (x : triangleGroup ⧸ cyclicSides) : x ∈ Subgroup.zpowers (q r) := by
  have hgen : Subgroup.closure ({r, h} : Set triangleGroup) ≤
      (Subgroup.zpowers (q r)).comap q := by
    rw [Subgroup.closure_le]
    intro y hy
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
    rcases hy with rfl | rfl
    · exact Subgroup.mem_zpowers (q r)
    · change q h ∈ Subgroup.zpowers (q r)
      rw [q_halfTurn]
      exact (Subgroup.zpowers (q r)).pow_mem (Subgroup.mem_zpowers (q r)) 4
  obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective cyclicSides x
  apply hgen
  rw [generated]
  exact Subgroup.mem_top y

theorem q_r_order : orderOf (q r) = 8 := by
  refine orderOf_eq_of_pow_and_pow_div_prime ?_ ?_
  · change q r ^ (8 : ℕ) = 1
    rw [← map_pow q, r_pow_eight, map_one]
  · intro p hp hdiv
    have hp2 : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
      (hp.dvd_of_dvd_pow (show p ∣ (2 : ℕ) ^ 3 from hdiv))
    subst p
    intro he
    have hmem : r ^ (4 : ℕ) ∈ cyclicSides := by
      apply (QuotientGroup.eq_one_iff (N := cyclicSides) (r ^ (4 : ℕ))).mp
      change q (r ^ (4 : ℕ)) = 1
      rw [map_pow]
      exact he
    let g : octagonGroup := ⟨_, (mem_sides_iff _).mp hmem⟩
    have hg : g = 1 := octagon_free g center (r_pow_center 4)
    exact rotation_pow_four_ne_one (congrArg Subtype.val hg)

theorem q_card : Nat.card (triangleGroup ⧸ cyclicSides) = 8 := by
  let e : Subgroup.zpowers (q r) ≃ (triangleGroup ⧸ cyclicSides) :=
    ⟨Subtype.val, fun x => ⟨x, q_generator x⟩, fun _ => rfl, fun _ => rfl⟩
  rw [← Nat.card_congr e, Nat.card_zpowers, q_r_order]

/-- The surjective character on the concrete triangle action. -/
def character : triangleGroup →* Multiplicative (ZMod 8) :=
  (zmodMulEquivOfGenerator q_generator q_card).symm.toMonoidHom.comp q

theorem character_r : character r = Multiplicative.ofAdd 1 :=
  zmodMulEquivOfGenerator_symm_apply_generator q_generator q_card

theorem character_h : character h = Multiplicative.ofAdd 4 := by
  change (zmodMulEquivOfGenerator q_generator q_card).symm (q h) = _
  rw [q_halfTurn, map_pow, zmodMulEquivOfGenerator_symm_apply_generator]
  decide +kernel

theorem character_surjective : Function.Surjective character :=
  (zmodMulEquivOfGenerator q_generator q_card).symm.surjective.comp
    (QuotientGroup.mk'_surjective cyclicSides)

end Bolza.R2EOctagonBelyiSide.Character
