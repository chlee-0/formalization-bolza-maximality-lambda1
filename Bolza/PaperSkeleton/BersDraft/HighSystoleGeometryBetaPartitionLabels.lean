/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.TorusTwoHoledCutModelBoundary
import Mathlib.Tactic.FinCases

@[expose] public section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaPartitionLabels

open Set

/-- The middle hole and its selected adjacent hole. The outer bank is
on the other side of either model partition. -/
def insideBank (b : Bool) (j : Fin 4) : Prop :=
  j = 2 ∨ j = (if b then 3 else 1)

private theorem adjacent_owners_distinct (E : Fin 2 × Bool ≃ Fin 4) :
    ∃ b : Bool, (E.symm 2).1 ≠ (E.symm (if b then 3 else 1)).1 := by
  by_contra h
  have hl : (E.symm 2).1 = (E.symm 1).1 := by
    by_contra hn
    exact h ⟨false, hn⟩
  have hr : (E.symm 2).1 = (E.symm 3).1 := by
    by_contra hn
    exact h ⟨true, hn⟩
  have ne₁ : E.symm (1 : Fin 4) ≠ E.symm 2 := fun he =>
    (by decide +kernel : (1 : Fin 4) ≠ 2) (E.symm.injective he)
  have ne₂ : E.symm (2 : Fin 4) ≠ E.symm 3 := fun he =>
    (by decide +kernel : (2 : Fin 4) ≠ 3) (E.symm.injective he)
  have ne₃ : E.symm (1 : Fin 4) ≠ E.symm 3 := fun he =>
    (by decide +kernel : (1 : Fin 4) ≠ 3) (E.symm.injective he)
  have h₁ : (E.symm 1).2 ≠ (E.symm 2).2 := fun he => ne₁ (Prod.ext hl.symm he)
  have h₂ : (E.symm 2).2 ≠ (E.symm 3).2 := fun he => ne₂ (Prod.ext hr he)
  have h₃ : (E.symm 1).2 ≠ (E.symm 3).2 := fun he => ne₃ (Prod.ext (hl.symm.trans hr) he)
  have bool_three : ∀ a b c : Bool, a ≠ b → b ≠ c → a ≠ c → False := by decide +kernel
  exact bool_three _ _ _ h₁ h₂ h₃

private theorem unique_inside_owner (E : Fin 2 × Bool ≃ Fin 4) (b : Bool)
    (h : (E.symm 2).1 ≠ (E.symm (if b then 3 else 1)).1)
    {i j : Fin 4} (hi : insideBank b i) (hj : insideBank b j)
    (he : (E.symm i).1 = (E.symm j).1) : i = j := by
  rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
  · rfl
  · exact (h he).elim
  · exact (h he.symm).elim
  · rfl

/-- Whatever order the actual banks have in the model, one of the two
adjacent pairs contains exactly one bank of each old cuff. -/
theorem exists_cross_partition_labels (E : Fin 2 × Bool ≃ Fin 4) :
    ∃ b : Bool, ∀ i : Fin 2, ∃ d : Bool,
      insideBank b (E (i,d)) ∧ ¬ insideBank b (E (i, Bool.not d)) := by
  obtain ⟨b, h⟩ := adjacent_owners_distinct E
  refine ⟨b, fun i => ?_⟩
  let j₀ : Fin 4 := 2
  let j₁ : Fin 4 := if b then 3 else 1
  have hchoose : ∃ j : Fin 4, insideBank b j ∧ (E.symm j).1 = i := by
    by_cases hi : (E.symm j₀).1 = i
    · exact ⟨j₀, Or.inl rfl, hi⟩
    · have hj : (E.symm j₁).1 = i := by
        have hne : (E.symm j₀).1 ≠ (E.symm j₁).1 := h
        have fin_two : ∀ a b c : Fin 2, a ≠ b → a ≠ c → b = c := by decide +kernel
        exact fin_two _ _ _ hne hi
      exact ⟨j₁, Or.inr rfl, hj⟩
  obtain ⟨j, hj, hij⟩ := hchoose
  let d := (E.symm j).2
  have he : E (i,d) = j := by
    have hpair : (i,d) = E.symm j := Prod.ext hij.symm rfl
    rw [hpair, E.apply_symm_apply]
  refine ⟨d, he.symm ▸ hj, fun hd => ?_⟩
  have he' : (E.symm (E (i, Bool.not d))).1 = (E.symm j).1 := by
    rw [E.symm_apply_apply, hij]
  have hs : E (i, Bool.not d) = j := unique_inside_owner E b h hd hj he'
  have heq := E.injective (hs.trans he.symm)
  have hd' : Bool.not d = d := congrArg Prod.snd heq
  have hne (bank : Bool) : Bool.not bank ≠ bank := by
    cases bank <;> decide +kernel
  exact hne d hd'

end Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaPartitionLabels
