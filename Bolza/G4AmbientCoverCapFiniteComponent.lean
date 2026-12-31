/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.G4AmbientCoverCapAccess
import all Bolza.G4AmbientCoverCapRelativeComponent
import Mathlib.Topology.Connected.Clopen

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.G4AmbientCoverCapFiniteComponent

open Set Topology
open G4AmbientCoverCapAccess (Joined)
open G4AmbientCoverCapRelativeComponent (joined_reverse)

private def FiniteJoined (W M : Set ℂ) (x y : ℂ) : Prop :=
  ∃ E : Set ℂ, E.Finite ∧ Joined (W \ (M \ E)) x y

private theorem finite_joined_trans {W M : Set ℂ} {x y z : ℂ}
    (h₀ : FiniteJoined W M x y) (h₁ : FiniteJoined W M y z) :
    FiniteJoined W M x z := by
  obtain ⟨A, hfA, hA⟩ := h₀
  obtain ⟨B, hfB, hB⟩ := h₁
  have hmono {E : Set ℂ} (he : E ⊆ A ∪ B) : W \ (M \ E) ⊆ W \ (M \ (A ∪ B)) :=
    fun _ h => ⟨h.1, fun hn => h.2 ⟨hn.1, fun hm => hn.2 (he hm)⟩⟩
  exact ⟨A ∪ B, hfA.union hfB, (hA.mono (hmono subset_union_left)).trans
    (hB.mono (hmono subset_union_right))⟩

private theorem finite_joined_reverse {W M : Set ℂ} {x y : ℂ}
    (h : FiniteJoined W M x y) : FiniteJoined W M y x := by
  obtain ⟨E, hf, hq⟩ := h
  exact ⟨E, hf, joined_reverse hq⟩

private theorem local_finite_join {W M : Set ℂ} {z w : ℂ} (hz : z ∈ W) (hw : w ∈ W)
    (h : Joined ((W \ M) ∪ {z, w}) z w) : FiniteJoined W M z w := by
  refine ⟨{z, w}, (finite_singleton w).insert z, h.mono ?_⟩
  rintro y (hy | hy)
  · exact ⟨hy.1, fun h' => hy.2 h'.1⟩
  · rcases hy with hzy | hwy
    · have hzy' : y = z := hzy
      subst y
      exact ⟨hz, fun h' => h'.2 (Or.inl rfl)⟩
    · have he := mem_singleton_iff.mp hwy
      subst y
      exact ⟨hw, fun h' => h'.2 (Or.inr (mem_singleton _))⟩

/-- Neighborhoods with endpoint-only contacts give a finite-contact
cap across any preconnected open band. Rejoining pieces never adds
points to their combined finite allowed set. -/
theorem exists_finite_contact_cap {W M : Set ℂ} (hc : IsPreconnected W)
    (hlocal : ∀ z ∈ W, ∃ N : Set ℂ, IsOpen N ∧ z ∈ N ∧ N ⊆ W ∧
      ∀ y ∈ N, Joined ((W \ M) ∪ {z, y}) z y)
    {a b : ℂ} (ha : a ∈ W) (hb : b ∈ W) (hab : a ≠ b) :
    ∃ (E : Set ℂ) (q : Path a b), E.Finite ∧ Function.Injective q ∧ range q ⊆ W ∧
      E = range q ∩ M := by
  classical
  let A := {z ∈ W | FiniteJoined W M a z}
  let B := {z ∈ W | ¬ FiniteJoined W M a z}
  have hA : IsOpen A := by
    apply isOpen_iff_mem_nhds.mpr
    intro z hz
    obtain ⟨N, hN, hzN, hNW, hNjoin⟩ := hlocal z hz.1
    exact Filter.mem_of_superset (hN.mem_nhds hzN) (fun w hw =>
      ⟨hNW hw, finite_joined_trans hz.2 (local_finite_join hz.1 (hNW hw) (hNjoin w hw))⟩)
  have hB : IsOpen B := by
    apply isOpen_iff_mem_nhds.mpr
    intro z hz
    obtain ⟨N, hN, hzN, hNW, hNjoin⟩ := hlocal z hz.1
    refine Filter.mem_of_superset (hN.mem_nhds hzN) (fun w hw => ⟨hNW hw, ?_⟩)
    intro hw'
    exact hz.2 (finite_joined_trans hw'
      (finite_joined_reverse (local_finite_join hz.1 (hNW hw) (hNjoin w hw))))
  have hAB : Disjoint A B := disjoint_left.mpr (fun _ h h' => h'.2 h.2)
  have hcover : W ⊆ A ∪ B := by
    intro z hz
    by_cases hj : FiniteJoined W M a z
    · exact Or.inl ⟨hz, hj⟩
    · exact Or.inr ⟨hz, hj⟩
  have hsub := hc.subset_left_of_subset_union hA hB hAB hcover
    ⟨a, ha, ha, ⟨∅, finite_empty, Or.inl rfl⟩⟩
  obtain ⟨E, hf, hj⟩ := (hsub hb).2
  rcases hj with he | ⟨q, hq, hqsub⟩
  · exact (hab he).elim
  · have hM : range q ∩ M ⊆ E := fun _ h =>
      Classical.byContradiction (fun hn => (hqsub h.1).2 ⟨h.2, hn⟩)
    exact ⟨range q ∩ M, q, hf.subset hM, hq, hqsub.trans sdiff_subset, rfl⟩

end Bolza.G4AmbientCoverCapFiniteComponent
