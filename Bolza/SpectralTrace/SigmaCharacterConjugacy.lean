/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.SpectralTrace.BolzaTriangleGeometryIndex
public import Mathlib.Algebra.Group.Conj
import Mathlib.Data.Fintype.Perm

/-! Conjugacy tests in the finite octahedral quotient. -/

@[expose] public section
set_option autoImplicit false

namespace Bolza.SpectralTrace.SigmaCharacterConjugacy

open TauCeti Equiv
open TriangleGroup

local notation "P" => Perm (Fin 4)
local notation "T" => TriangleGroup 2 3 4
local notation "x₄" => (Equiv.swap (0 : Fin 4) 1)
local instance permFinFour : Fintype P := fintypePerm

private def threeCycle : P := List.formPerm [1, 2, 3]
private def fourCycle : P := List.formPerm [0, 1, 3, 2]

private theorem conj_lift {p g : T} (h : ∃ a : P, a * octahedralRep p * a⁻¹ = octahedralRep g) :
    IsConj p g := by
  obtain ⟨a, ha⟩ := h
  obtain ⟨b, hb⟩ := equivOctahedral.surjective a
  rw [equivOctahedral_apply] at hb
  refine isConj_iff.mpr ⟨b, equivOctahedral.injective ?_⟩
  simpa only [map_mul, map_inv, equivOctahedral_apply, hb] using ha

set_option maxHeartbeats 800000 in
private theorem perm_conj_z :
    ∀ g : P, g ^ 4 = 1 → g ^ 2 ≠ 1 → ∃ a : P, a * fourCycle * a⁻¹ = g := by
  decide +kernel

set_option maxHeartbeats 800000 in
private theorem perm_conj_y :
    ∀ g : P, g ^ 4 ≠ 1 → ∃ a : P, a * threeCycle * a⁻¹ = g := by
  decide +kernel

set_option maxHeartbeats 800000 in
private theorem perm_conj_cases :
    ∀ g : P, g = 1 ∨ (∃ a : P, a * x₄ * a⁻¹ = g) ∨ (∃ a : P, a * threeCycle * a⁻¹ = g) ∨
      (∃ a : P, a * fourCycle * a⁻¹ = g) ∨ (∃ a : P, a * fourCycle ^ 2 * a⁻¹ = g) := by
  decide +kernel

theorem conj_z {g : T} (h₄ : g ^ 4 = 1) (h₂ : g ^ 2 ≠ 1) : IsConj (z 2 3 4) g := by
  have h₄' : octahedralRep g ^ 4 = 1 := by
    rw [← octahedralRep.map_pow, h₄, octahedralRep.map_one]
  have h₂' : octahedralRep g ^ 2 ≠ 1 := by
    intro h
    apply h₂
    apply equivOctahedral.injective
    simpa only [map_pow, map_one, equivOctahedral_apply] using h
  apply conj_lift
  simpa only [octahedralRep_z, fourCycle] using perm_conj_z (octahedralRep g) h₄' h₂'

theorem conj_y {g : T} (h : g ^ 4 ≠ 1) : IsConj (y 2 3 4) g := by
  have h₄ : octahedralRep g ^ 4 ≠ 1 := by
    intro he
    apply h
    apply equivOctahedral.injective
    simpa only [map_pow, map_one, equivOctahedral_apply] using he
  apply conj_lift
  simpa only [octahedralRep_y, threeCycle] using perm_conj_y (octahedralRep g) h₄

theorem conj_cases (g : T) :
    g = 1 ∨ IsConj (x 2 3 4) g ∨ IsConj (y 2 3 4) g ∨
      IsConj (z 2 3 4) g ∨ IsConj (z 2 3 4 ^ 2) g := by
  rcases perm_conj_cases (octahedralRep g) with h | h | h | h | h
  · exact Or.inl (equivOctahedral.injective (by simpa only [map_one, equivOctahedral_apply] using h))
  · exact Or.inr (Or.inl (conj_lift (by simpa only [octahedralRep_x] using h)))
  · exact Or.inr (Or.inr (Or.inl (conj_lift (by simpa only [octahedralRep_y, threeCycle] using h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (conj_lift (by simpa only [octahedralRep_z, fourCycle] using h)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (conj_lift (by simpa only [map_pow, octahedralRep_z, fourCycle] using h)))))

end Bolza.SpectralTrace.SigmaCharacterConjugacy
