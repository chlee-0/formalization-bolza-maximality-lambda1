/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.R2EOctagonBelyiSide.Character

/-! The order-eight quotient acts on the literal arithmetic octagon quotient. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.R2EOctagonBelyiSide.Deck

open Topology
open scoped UpperHalfPlane
open Bolza.R2EOctagonBelyiSide.Action
open Bolza.R2EOctagonBelyiSide.Character
open ThinPartEmbeddedCollar ThinPartAmbientCharts

/-- The normal arithmetic subgroup viewed inside the triangle group gives this deck group. -/
abbrev DeckGroup := triangleGroup ⧸ cyclicSides

theorem deckGroup_card : Nat.card DeckGroup = 8 := q_card

instance deckGroupFinite : Finite DeckGroup :=
  Nat.finite_of_card_ne_zero (by rw [deckGroup_card]; exact Nat.succ_ne_zero 7)

private theorem conjugate_octagon (g : triangleGroup) (k : octagonGroup) :
    (g : ℍ ≃ᵢ ℍ) * (k : ℍ ≃ᵢ ℍ) * (g : ℍ ≃ᵢ ℍ)⁻¹ ∈ octagonGroup := by
  let k' : triangleGroup := ⟨(k : ℍ ≃ᵢ ℍ), octagon_le_triangle k.property⟩
  exact (mem_sides_iff (g * k' * g⁻¹)).mp
    (sidesNormal.conj_mem k' ((mem_sides_iff k').mpr k.property) g)

theorem q_inj_fixed (z : ℍ) (k l : triangleGroup)
    (hk : (k : ℍ ≃ᵢ ℍ) z = z) (hl : (l : ℍ ≃ᵢ ℍ) z = z) (he : q k = q l) : k = l := by
  have hq : q (k * l⁻¹) = 1 := by rw [map_mul, map_inv, he, mul_inv_cancel]
  have hn := (QuotientGroup.eq_one_iff (N := cyclicSides) (k * l⁻¹)).mp hq
  let g : octagonGroup := ⟨(↑(k * l⁻¹) : ℍ ≃ᵢ ℍ), (mem_sides_iff _).mp hn⟩
  have hli := (l : ℍ ≃ᵢ ℍ).symm_apply_apply z
  rw [hl] at hli
  have hg : (g : ℍ ≃ᵢ ℍ) z = z := by
    change ((k : ℍ ≃ᵢ ℍ) * (l : ℍ ≃ᵢ ℍ)⁻¹) z = z
    rw [IsometryEquiv.mul_apply]
    change (k : ℍ ≃ᵢ ℍ) ((l : ℍ ≃ᵢ ℍ).symm z) = z
    rwa [hli]
  have hval : (g : ℍ ≃ᵢ ℍ) = 1 :=
    congrArg (fun a : octagonGroup => (a : ℍ ≃ᵢ ℍ)) (OctagonTopology.octagon_free g z hg)
  apply eq_of_mul_inv_eq_one
  apply Subtype.ext
  exact hval

/-- The triangle action descends before taking the quotient by its arithmetic subgroup. -/
instance triangleActionOnOct : MulAction triangleGroup XOct where
  smul g := Quotient.map (fun z => (g : ℍ ≃ᵢ ℍ) z) (by
    intro z w hw
    obtain ⟨k, hk⟩ := hw
    refine ⟨⟨_, conjugate_octagon g k⟩, ?_⟩
    change ((g : ℍ ≃ᵢ ℍ) * (k : ℍ ≃ᵢ ℍ) * (g : ℍ ≃ᵢ ℍ)⁻¹) ((g : ℍ ≃ᵢ ℍ) z) =
      (g : ℍ ≃ᵢ ℍ) w
    rw [IsometryEquiv.mul_apply, IsometryEquiv.mul_apply, IsometryEquiv.inv_apply_self, hk])
  one_smul x := Quotient.inductionOn x (fun _ => rfl)
  mul_smul g k x := Quotient.inductionOn x (fun _ => rfl)

theorem triangle_smul_pOct (g : triangleGroup) (z : ℍ) :
    g • pOct z = pOct ((g : ℍ ≃ᵢ ℍ) z) := rfl

theorem sides_act_trivially : cyclicSides ≤ (MulAction.toPermHom triangleGroup XOct).ker := by
  intro g hg
  apply MonoidHom.mem_ker.mpr
  ext x
  induction x using Quotient.inductionOn with
  | _ z =>
    change g • pOct z = pOct z
    rw [triangle_smul_pOct]
    exact projection_invariant octagonGroup ⟨_, (mem_sides_iff g).mp hg⟩ z

/-- The deck permutations of the arithmetic quotient, induced by the given matrix motions. -/
def deckPerm : DeckGroup →* Equiv.Perm XOct :=
  QuotientGroup.lift cyclicSides (MulAction.toPermHom triangleGroup XOct) sides_act_trivially

instance octagonDeckAction : MulAction DeckGroup XOct := MulAction.compHom XOct deckPerm

@[simp] theorem q_smul_pOct (g : triangleGroup) (z : ℍ) :
    q g • pOct z = pOct ((g : ℍ ≃ᵢ ℍ) z) := by
  change deckPerm (q g) (pOct z) = _
  rw [deckPerm, QuotientGroup.mk'_apply, QuotientGroup.lift_mk]
  exact triangle_smul_pOct g z

instance octagonDeckContinuous : ContinuousConstSMul DeckGroup XOct where
  continuous_const_smul g := by
    obtain ⟨k, rfl⟩ := QuotientGroup.mk'_surjective cyclicSides g
    apply (isQuotientMap_quotient_mk' (s := ambientOrbit octagonGroup)).continuous_iff.mpr
    change Continuous (fun z => q k • pOct z)
    simpa only [q_smul_pOct, Function.comp_def] using
      (ambientProjection_continuous octagonGroup).comp (k : ℍ ≃ᵢ ℍ).continuous

/-- Equality downstairs is exactly membership in the finite deck orbit upstairs. -/
theorem triangleMap_eq_iff_orbit {x y : XOct} :
    triangleMap x = triangleMap y ↔ x ∈ MulAction.orbit DeckGroup y := by
  induction x using Quotient.inductionOn with
  | _ z =>
    induction y using Quotient.inductionOn with
    | _ w =>
      change triangleMap (pOct z) = triangleMap (pOct w) ↔
        pOct z ∈ MulAction.orbit DeckGroup (pOct w)
      rw [triangleMap_pOct, triangleMap_pOct, eq_comm,
        ambientProjection_eq_iff, MulAction.mem_orbit_iff]
      constructor
      · rintro ⟨g, hg⟩
        exact ⟨q g, (q_smul_pOct g w).trans (congrArg pOct hg)⟩
      · rintro ⟨g, hg⟩
        obtain ⟨k, rfl⟩ := QuotientGroup.mk'_surjective cyclicSides g
        rw [q_smul_pOct] at hg
        obtain ⟨a, ha⟩ := (ambientProjection_eq_iff octagonGroup _ _).mp hg
        let a' : triangleGroup := ⟨(a : ℍ ≃ᵢ ℍ), octagon_le_triangle a.property⟩
        exact ⟨a' * k, ha⟩

theorem triangleMap_deck_invariant (g : DeckGroup) (x : XOct) :
    triangleMap (g • x) = triangleMap x :=
  triangleMap_eq_iff_orbit.mpr ⟨g, rfl⟩

end Bolza.R2EOctagonBelyiSide.Deck
