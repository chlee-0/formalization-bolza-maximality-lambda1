/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PeakTriple.AnnularCut
import Mathlib.Data.Finset.Card
import Lean.Elab.Tactic.Omega

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.G4AmbientJointDiskRimFourMarks

open Set TauCeti
open PeakTriple.AnnularCut (Cut banks)

/-- A cyclic listing of four distinct points has distinct opposite
marks, regardless of which arm supplied each point. -/
theorem opposite_marks_ne {a b c d x y z w : ℂ}
    (hm : ({a,b,c,d} : Set ℂ) = {x,y,z,w})
    (hxy : x ≠ y) (hxz : x ≠ z) (hxw : x ≠ w)
    (hyz : y ≠ z) (hyw : y ≠ w) (hzw : z ≠ w) : a ≠ c ∧ b ≠ d := by
  classical
  have he : ({a,b,c,d} : Finset ℂ) = {x,y,z,w} := by
    ext t
    simpa only [Finset.mem_insert, Finset.mem_singleton, mem_insert_iff, mem_singleton_iff] using
      (Set.ext_iff.mp hm t)
  have hx : x ∉ ({y,z,w} : Finset ℂ) := by simp [hxy, hxz, hxw]
  have hy : y ∉ ({z,w} : Finset ℂ) := by simp [hyz, hyw]
  have hz : z ∉ ({w} : Finset ℂ) := by simp [hzw]
  have hcard : ({a,b,c,d} : Finset ℂ).card = 4 := by
    rw [he, Finset.card_insert_of_notMem hx, Finset.card_insert_of_notMem hy,
      Finset.card_insert_of_notMem hz, Finset.card_singleton]
  constructor
  · intro h
    have hmem : a ∈ ({b,c,d} : Finset ℂ) := by simp [h]
    rw [Finset.card_insert_of_mem hmem] at hcard
    have hle : ({b,c,d} : Finset ℂ).card ≤ 3 := Finset.card_le_three
    omega
  · intro h
    have hmem : b ∈ ({c,d} : Finset ℂ) := by simp [h]
    have hle : ({a,b,c,d} : Finset ℂ).card ≤ ({b,c,d} : Finset ℂ).card + 1 :=
      Finset.card_insert_le _ _
    rw [Finset.card_insert_of_mem hmem] at hle
    have hle' : ({c,d} : Finset ℂ).card ≤ 2 := Finset.card_le_two
    omega

/-- The two first-lift marks are on disjoint banks. The other two
are off the banks and belong to disjoint second-lift arms. -/
theorem opposite_marks_of_arms (P : Cut) {a b c d : ℂ} (s t : unitInterval)
    {x y v w : ℂ} (p : Path x y) (q : Path v w) (u e : unitInterval)
    (hpq : Disjoint (range p) (range q))
    (hp : p u ∉ banks P) (hq : q e ∉ banks P)
    (hm : ({a,b,c,d} : Set ℂ) = {P.first.path s,P.second.path t,p u,q e}) :
    a ≠ c ∧ b ≠ d := by
  have ha : P.first.path s ∈ range P.first.path := mem_range_self s
  have hb : P.second.path t ∈ range P.second.path := mem_range_self t
  exact opposite_marks_ne hm
    (fun h => disjoint_left.mp P.disjoint ha (h.symm ▸ hb))
    (fun h => hp (Or.inl (h ▸ ha))) (fun h => hq (Or.inl (h ▸ ha)))
    (fun h => hp (Or.inr (h ▸ hb))) (fun h => hq (Or.inr (h ▸ hb)))
    (fun h => disjoint_left.mp hpq (mem_range_self u) (h.symm ▸ mem_range_self e))

end Bolza.G4AmbientJointDiskRimFourMarks
