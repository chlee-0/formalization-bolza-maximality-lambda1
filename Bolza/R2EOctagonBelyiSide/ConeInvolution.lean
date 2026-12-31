/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.R2EOctagonBelyiSide.BranchIsolation
public import Bolza.R2EOctagonBelyiSide.MidpointFiber
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

/-! Every exceptional fiber is fixed by the unique deck involution. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.R2EOctagonBelyiSide.ConeInvolution

open Set
open scoped UpperHalfPlane
open Bolza.R2EOctagonBelyiSide.Action
open Bolza.R2EOctagonBelyiSide.Character
open Bolza.R2EOctagonBelyiSide.Deck
open Bolza.R2EOctagonBelyiSide.BranchIsolation
open Bolza.R2EOctagonBelyiSide.RegularCover
open Bolza.R2EOctagonBelyiSide.TriangleProper (stabilizer_injects)

theorem q_r_pow_ne_one {n : ℕ} (hpos : 0 < n) (hlt : n < 8) : q r ^ n ≠ 1 := by
  intro he
  have hd := orderOf_dvd_of_pow_eq_one he
  rw [q_r_order] at hd
  exact (not_le_of_gt hlt) (Nat.le_of_dvd hpos hd)

theorem q_h_ne_one : q h ≠ 1 := by
  rw [q_halfTurn]
  exact q_r_pow_ne_one (by norm_num) (by norm_num)

theorem involution_mem_of_nonidentity {S : Subgroup DeckGroup} {d : DeckGroup}
    (hd : d ∈ S) (hne : d ≠ 1) : q h ∈ S := by
  obtain ⟨n, hn, rfl⟩ := MidpointFiber.deck_power d
  have hc (j : ℕ) (hj : (n * j) % 8 = 4) : q h ∈ S := by
    have hp := S.pow_mem hd j
    rw [← pow_mul, ← pow_mod_orderOf (q r) (n * j), q_r_order, hj, ← q_halfTurn] at hp
    exact hp
  interval_cases n
  · exact (hne (pow_zero _)).elim
  · exact hc 4 (by norm_num)
  · exact hc 2 (by norm_num)
  · exact hc 4 (by norm_num)
  · exact hc 1 (by norm_num)
  · exact hc 4 (by norm_num)
  · exact hc 2 (by norm_num)
  · exact hc 4 (by norm_num)

theorem exceptional_of_fixed {z : ℍ} (g : triangleGroup)
    (hg : (g : ℍ ≃ᵢ ℍ) z = z) (hne : q g ≠ 1) : pTriangle z ∈ regularValuesᶜ := by
  intro h
  have hg1 := (regularValues_pTriangle_iff z).mp h g hg
  exact hne (by rw [hg1, map_one])

theorem exceptional_has_halfTurn_lift {z : ℍ} (hz : pTriangle z ∈ regularValuesᶜ) :
    ∃ g : triangleGroup, q g = q h ∧ (g : ℍ ≃ᵢ ℍ) z = z := by
  classical
  have hf : ∃ g : triangleGroup, (g : ℍ ≃ᵢ ℍ) z = z ∧ g ≠ 1 := by
    by_contra hn
    apply hz
    refine (regularValues_pTriangle_iff z).mpr fun g hgz => ?_
    by_contra hne
    exact hn ⟨g, hgz, hne⟩
  obtain ⟨g, hg, hne⟩ := hf
  have hq : q g ≠ 1 := by
    intro he
    exact hne (stabilizer_injects z (MulAction.mem_stabilizer_iff.mpr hg)
      (MulAction.stabilizer triangleGroup z).one_mem (he.trans (map_one q).symm))
  have hs : q g ∈ MulAction.stabilizer DeckGroup (pOct z) := by
    apply MulAction.mem_stabilizer_iff.mpr
    rw [q_smul_pOct, hg]
  exact deck_fixed_lifts (q h) z
    (MulAction.mem_stabilizer_iff.mp (involution_mem_of_nonidentity hs hq))

end Bolza.R2EOctagonBelyiSide.ConeInvolution
