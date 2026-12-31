/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BolzaFN.C7Theta.SlitOctantAdjacency
import Mathlib.Tactic.FinCases

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BolzaFN.C7Theta.SlitConnectedness

open Set Topology
open SlitComplement (uncut)
open SlitOctantPath (sign center center_mem joined_center)
open SlitOctantAdjacency (adjacent retained)

private def v (a b c : Bool) : Fin 3 → Bool := ![a, b, c]

private theorem change_first (a a' b c : Bool) (h : b = true ∨ c = false) :
    JoinedIn uncut (center (v a b c)) (center (v a' b c)) := by
  have hr : retained (v a b c) 0 := h
  refine adjacent (v a b c) (v a' b c) 0 hr ?_
  intro j hj
  fin_cases j
  · exact (hj rfl).elim
  · rfl
  · rfl

private theorem change_second (a b b' c : Bool) (h : c = true ∨ a = false) :
    JoinedIn uncut (center (v a b c)) (center (v a b' c)) := by
  have hr : retained (v a b c) 1 := h
  refine adjacent (v a b c) (v a b' c) 1 hr ?_
  intro j hj
  fin_cases j
  · rfl
  · exact (hj rfl).elim
  · rfl

private theorem change_third (a b c c' : Bool) (h : a = true ∨ b = false) :
    JoinedIn uncut (center (v a b c)) (center (v a b c')) := by
  have hr : retained (v a b c) 2 := h
  refine adjacent (v a b c) (v a b c') 2 hr ?_
  intro j hj
  fin_cases j
  · rfl
  · rfl
  · exact (hj rfl).elim

private theorem centers_joined (a b c : Bool) :
    JoinedIn uncut (center (v true true true)) (center (v a b c)) := by
  have hx := change_first true false true true (Or.inl rfl)
  have hy := change_second true true false true (Or.inl rfl)
  have hz := change_third true true true false (Or.inl rfl)
  have hxy := hx.trans (change_second false true false true (Or.inr rfl))
  have hxz := hz.trans (change_first true false true false (Or.inr rfl))
  have hyz := hy.trans (change_third true false true false (Or.inl rfl))
  have hxyz := hyz.trans (change_first true false false false (Or.inr rfl))
  cases a <;> cases b <;> cases c
  · exact hxyz
  · exact hxy
  · exact hxz
  · exact hx
  · exact hyz
  · exact hy
  · exact hz
  · exact JoinedIn.refl (center_mem _)

/-- The eight octant centers are joined through seven uncut edge
midpoints. Every point of the slit complement joins one center. -/
theorem uncut_pathConnected : IsPathConnected uncut := by
  refine ⟨center (v true true true), center_mem _, ?_⟩
  intro p hp
  let w (j : Fin 3) : Bool := if 0 ≤ p.val j then true else false
  have hs (j : Fin 3) : 0 ≤ sign (w j) * p.val j := by
    by_cases hj : 0 ≤ p.val j
    · simpa [w, hj, sign] using hj
    · simpa [w, hj, sign] using neg_nonneg.mpr (le_of_not_ge hj)
  have hw : v (w 0) (w 1) (w 2) = w := by
    funext i
    fin_cases i <;> rfl
  have h := centers_joined (w 0) (w 1) (w 2)
  rw [hw] at h
  exact h.trans (joined_center w hp hs).symm

theorem uncut_connected : IsConnected uncut := uncut_pathConnected.isConnected

end Bolza.PaperSkeleton.BolzaFN.C7Theta.SlitConnectedness
