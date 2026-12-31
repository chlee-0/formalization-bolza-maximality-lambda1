/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.R2EOctagonBelyiSide.Deck

/-! The inclusion-induced map is an eight-sheeted cover at the free orbits. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.R2EOctagonBelyiSide.RegularCover

open Set Topology
open scoped UpperHalfPlane
open Bolza.R2EOctagonBelyiSide.Action
open Bolza.R2EOctagonBelyiSide.Character
open Bolza.R2EOctagonBelyiSide.Deck
open Bolza.R2EOctagonBelyiSide.OctagonTopology

/-- The values with a free deck orbit. The cone orbit calculation identifies the complement. -/
def regularValues : Set TriangleQuotient :=
  triangleMap '' {x | MulAction.stabilizer DeckGroup x = ⊥}

theorem regularValues_open : IsOpen regularValues := by
  have he : {x : XOct | MulAction.stabilizer DeckGroup x = ⊥} =
      ⋂ g : {g : DeckGroup // g ≠ 1}, {x : XOct | (g : DeckGroup) • x ≠ x} := by
    ext x
    simp only [mem_setOf_eq, mem_iInter]
    constructor
    · intro hx g he
      have hg := MulAction.mem_stabilizer_iff.mpr he
      rw [hx, Subgroup.mem_bot] at hg
      exact g.property hg
    · intro hx
      refine le_antisymm ?_ bot_le
      intro g hg
      apply Subgroup.mem_bot.mpr
      by_contra hne
      exact hx ⟨g, hne⟩ (MulAction.mem_stabilizer_iff.mp hg)
  unfold regularValues
  rw [he]
  exact triangleMap_open _ <| isOpen_iInter_of_finite fun g =>
    (isClosed_eq (continuous_const_smul (g : DeckGroup)) continuous_id).isOpen_compl

private theorem triangleMap_isQuotientMap : IsQuotientMap triangleMap :=
  triangleMap_open.isQuotientMap triangleMap_continuous triangleMap_surjective

/-- The finite deck action is properly discontinuous, including at its nonfree points. -/
theorem deckProperlyDiscontinuous : ProperlyDiscontinuousSMul DeckGroup XOct :=
  ⟨fun _ _ => Set.toFinite _⟩

theorem isCoveringMapOn_regularValues : IsCoveringMapOn triangleMap regularValues := by
  letI deckProper := deckProperlyDiscontinuous
  letI octagonLocallyCompact := ThinPartAmbientLocalTests.ambient_locallyCompact octagonGroup localDisjoint
  exact triangleMap_isQuotientMap.isCoveringMapOn_of_properlyDiscontinuousSMul
    triangleMap_eq_iff_orbit

theorem smul_injective_at (x : XOct) (hx : MulAction.stabilizer DeckGroup x = ⊥) :
    Function.Injective (fun g : DeckGroup => g • x) := by
  intro g k h
  change g • x = k • x at h
  have he : (k⁻¹ * g) • x = x := by rw [mul_smul, h, inv_smul_smul]
  have hm : k⁻¹ * g ∈ MulAction.stabilizer DeckGroup x := he
  rw [hx, Subgroup.mem_bot] at hm
  exact (inv_mul_eq_one.mp hm).symm

/-- A selected point of a free fiber identifies that fiber with its deck orbit. -/
def regularFiberFromDeck (x : XOct) (hx : MulAction.stabilizer DeckGroup x = ⊥) :
    DeckGroup ≃ (triangleMap ⁻¹' {triangleMap x} : Set XOct) :=
  Equiv.ofBijective (fun g : DeckGroup =>
      (⟨g • x, triangleMap_deck_invariant g x⟩ : (triangleMap ⁻¹' {triangleMap x} : Set XOct)))
    ⟨fun _ _ h => smul_injective_at x hx (congrArg Subtype.val h), by
      rintro ⟨y, hy⟩
      obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.mp (triangleMap_eq_iff_orbit.mp hy)
      exact ⟨g, Subtype.ext hg⟩⟩

@[simp] theorem regularFiberFromDeck_apply (x : XOct)
    (hx : MulAction.stabilizer DeckGroup x = ⊥) (g : DeckGroup) :
    regularFiberFromDeck x hx g = ⟨g • x, triangleMap_deck_invariant g x⟩ :=
  Equiv.ofBijective_apply _ _ _

/-- Number a free fiber from any selected point by the cyclic character. -/
def regularFiberLabels (x : XOct) (hx : MulAction.stabilizer DeckGroup x = ⊥) :
    (triangleMap ⁻¹' {triangleMap x} : Set XOct) ≃ Multiplicative (ZMod 8) :=
  (regularFiberFromDeck x hx).symm.trans
    (zmodMulEquivOfGenerator q_generator q_card).symm.toEquiv

theorem regularFiberLabels_rotation (x : XOct) (hx : MulAction.stabilizer DeckGroup x = ⊥) :
    regularFiberLabels x hx ⟨q r • x, triangleMap_deck_invariant (q r) x⟩ =
      Multiplicative.ofAdd 1 := by
  unfold regularFiberLabels
  rw [Equiv.trans_apply, ← regularFiberFromDeck_apply x hx (q r), Equiv.symm_apply_apply]
  exact zmodMulEquivOfGenerator_symm_apply_generator q_generator q_card

/-- Each regular fiber has eight points, for the actual orbit map. -/
theorem regularFiber_eight (y : TriangleQuotient) (hy : y ∈ regularValues) :
    Nonempty ((triangleMap ⁻¹' {y} : Set XOct) ≃ Fin 8) := by
  obtain ⟨x, hx, rfl⟩ := hy
  let labels : (triangleMap ⁻¹' {triangleMap x} : Set XOct) ≃ ZMod 8 :=
    (regularFiberLabels x hx).trans Multiplicative.toAdd
  exact ⟨labels.trans (ZMod.finEquiv 8).symm.toEquiv⟩

end Bolza.R2EOctagonBelyiSide.RegularCover
