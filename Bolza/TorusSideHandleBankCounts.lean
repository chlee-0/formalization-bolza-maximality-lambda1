/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.TorusSideHandleSideLabels
import Mathlib.SetTheory.Cardinal.Finite

@[expose] public section
set_option autoImplicit false

namespace Bolza.TorusSideHandleBankCounts

open Set Topology

private theorem frontier_nonempty_of_open_proper {Y : Type*} [TopologicalSpace Y] [ConnectedSpace Y]
    {U : Set Y} (ho : IsOpen U) (hne : U.Nonempty) (hproper : U ≠ univ) : (frontier U).Nonempty := by
  by_contra h
  have hc : closure U ⊆ U := by
    intro z hz
    by_contra hnot
    apply h
    exact ⟨z, ho.frontier_eq.symm ▸ ⟨hz, hnot⟩⟩
  have hclosed : IsClosed U := (Subset.antisymm hc subset_closure) ▸ isClosed_closure
  exact hproper (IsClopen.eq_univ ⟨hclosed, ho⟩ hne)

/-- Each nonempty proper open side has a frontier point, so its frontier
presentation has an incident label. -/
theorem incident_surjective_of_frontiers {Y ι β : Type*} [TopologicalSpace Y] [ConnectedSpace Y]
    (V : ι → Set Y) (bank : β → Set Y) (incident : β → ι)
    (hopen : ∀ i, IsOpen (V i)) (hne : ∀ i, (V i).Nonempty) (hproper : ∀ i, V i ≠ univ)
    (hfrontier : ∀ i, frontier (V i) = ⋃ q : {q : β // incident q = i}, bank q.val) :
    Function.Surjective incident := by
  intro i
  obtain ⟨z, hz⟩ := frontier_nonempty_of_open_proper (hopen i) (hne i) (hproper i)
  rw [hfrontier] at hz
  obtain ⟨q, _⟩ := mem_iUnion.mp hz
  exact ⟨q.val, q.property⟩

private theorem bank_cases (q : Fin 1 × Bool) : q = (0, false) ∨ q = (0, true) := by
  obtain ⟨l, s⟩ := q
  have h : l = 0 := Subsingleton.elim _ _
  subst l
  cases s
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- Two signed banks surjecting onto a side set with two distinct labels
have singleton fibres. -/
theorem boundary_fiber_card_one {ι : Type*} (incident : Fin 1 × Bool → ι) {i j : ι}
    (hij : i ≠ j) (hsurj : Function.Surjective incident) (k : ι) :
    Nat.card {q : Fin 1 × Bool // incident q = k} = 1 := by
  have hbank : incident (0, false) ≠ incident (0, true) := by
    intro h
    have hconst (q : Fin 1 × Bool) : incident q = incident (0, false) := by
      rcases bank_cases q with he | he
      · exact congrArg incident he
      · exact (congrArg incident he).trans h.symm
    obtain ⟨p, hp⟩ := hsurj i
    obtain ⟨q, hq⟩ := hsurj j
    exact hij (hp.symm.trans ((hconst p).trans ((hconst q).symm.trans hq)))
  have hinj : Function.Injective incident := by
    intro p q he
    rcases bank_cases p with rfl | rfl <;> rcases bank_cases q with rfl | rfl
    · rfl
    · exact (hbank he).elim
    · exact (hbank he.symm).elim
    · rfl
  obtain ⟨q, hq⟩ := hsurj k
  letI bankFiberSubsingleton : Subsingleton {d : Fin 1 × Bool // incident d = k} :=
    ⟨fun a d => Subtype.ext (hinj (a.property.trans d.property.symm))⟩
  exact Nat.card_of_subsingleton (⟨q, hq⟩ : {d : Fin 1 × Bool // incident d = k})

end Bolza.TorusSideHandleBankCounts
