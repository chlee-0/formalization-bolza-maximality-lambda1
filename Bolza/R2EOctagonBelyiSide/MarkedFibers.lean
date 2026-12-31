/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.R2EOctagonBelyiSide.Deck
public import Bolza.R2EOctagonBelyiSide.Vertex

/-! A full inertia generator fixes the whole fiber over the corresponding triangle point. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.R2EOctagonBelyiSide.MarkedFibers

open Set
open scoped UpperHalfPlane
open Bolza.R2EOctagonBelyiSide.Action
open Bolza.R2EOctagonBelyiSide.Character
open Bolza.R2EOctagonBelyiSide.Deck
open Bolza.R2EOctagonBelyiSide.Points (center rotation_center)
open Bolza.R2EOctagonBelyiSide.Vertex (vertex product_vertex)

private theorem singleton_of_fixed_generator (x : XOct) (g : DeckGroup)
    (hg : ∀ k : DeckGroup, k ∈ Subgroup.zpowers g) (hfix : g • x = x) :
    triangleMap ⁻¹' {triangleMap x} = {x} := by
  ext y
  change triangleMap y = triangleMap x ↔ y = x
  constructor
  · intro he
    obtain ⟨k, hk⟩ := MulAction.mem_orbit_iff.mp (triangleMap_eq_iff_orbit.mp he)
    have hsub : Subgroup.zpowers g ≤ MulAction.stabilizer DeckGroup x :=
      Subgroup.zpowers_le_of_mem (MulAction.mem_stabilizer_iff.mpr hfix)
    exact hk.symm.trans (MulAction.mem_stabilizer_iff.mp (hsub (hg k)))
  · rintro rfl
    rfl

theorem vertex_deck_generator (k : DeckGroup) : k ∈ Subgroup.zpowers (q (r * h)) := by
  have h5 : q (r * h) = q r ^ (5 : ℕ) := by
    rw [map_mul, q_halfTurn, pow_succ' (q r) 4]
  have h8 : q r ^ (8 : ℕ) = 1 := by rw [← map_pow, r_pow_eight, map_one]
  have hr : q r ∈ Subgroup.zpowers (q (r * h)) := by
    refine Subgroup.mem_zpowers_iff.mpr ⟨(5 : ℕ), ?_⟩
    rw [zpow_natCast, h5, ← pow_mul]
    change q r ^ (8 * 3 + 1 : ℕ) = q r
    rw [pow_add, pow_mul, h8, one_pow, pow_one, one_mul]
  exact (Subgroup.zpowers_le_of_mem hr) (q_generator k)

theorem fiber_center : triangleMap ⁻¹' {pTriangle center} = {pOct center} := by
  rw [← triangleMap_pOct]
  apply singleton_of_fixed_generator (pOct center) (q r) q_generator
  rw [q_smul_pOct]
  exact congrArg pOct rotation_center

theorem fiber_vertex : triangleMap ⁻¹' {pTriangle vertex} = {pOct vertex} := by
  rw [← triangleMap_pOct]
  apply singleton_of_fixed_generator (pOct vertex) (q (r * h)) vertex_deck_generator
  rw [q_smul_pOct]
  exact congrArg pOct product_vertex

end Bolza.R2EOctagonBelyiSide.MarkedFibers
