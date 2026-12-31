/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.MetricPants.ActualEnds
public import Bolza.PaperSkeleton.MetricPants.PlanarEnds
import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Sets
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

/-!
G8. Classify the actual signed half-collars of any supplied pants decomposition.
We count ends of an open side. Two signs of the same cuff still label distinct
ends when they lie in the same side. No assumption on the frontier of the closure
or on the area of a side is needed in the count.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.Incidence

open Bolza.PaperSkeleton.Model Bolza.PaperSkeleton.Theta
open Bolza.PaperSkeleton.MetricPants.ActualCollars
open Bolza.PaperSkeleton.MetricPants.ActualEnds
open Bolza.PaperSkeleton.MetricPants.PlanarEnds
open Bolza.PaperSkeleton.MetricPants.EndComparison

variable {X : GenusTwo} {l : Lengths} {D : PantsDecomposition X l}

/-- Side reached by moving in the specified normal direction. -/
def tag (A : Collars D) (q : Fin 3 × Bool) : Bool :=
  Classical.choose (halfImage_one_side A A.positive le_rfl q)

theorem tag_spec (A : Collars D) (q : Fin 3 × Bool) :
    halfImage A A.width q ⊆ D.side (tag A q) :=
  Classical.choose_spec (halfImage_one_side A A.positive le_rfl q)

/-- Disjointness makes the choice of side unique. -/
theorem tag_iff (A : Collars D) (q : Fin 3 × Bool) (b : Bool) :
    tag A q = b ↔ halfImage A A.width q ⊆ D.side b := by
  constructor
  · intro he
    rw [← he]
    exact tag_spec A q
  · intro hs
    obtain ⟨x, hx⟩ := (halfImage_connected A A.positive q).nonempty
    have unique_side {a c : Bool} (ha : x ∈ D.side a) (hc : x ∈ D.side c) : a = c := by
      cases a <;> cases c
      · rfl
      · exact (Set.disjoint_left.mp D.sides_disjoint ha hc).elim
      · exact (Set.disjoint_left.mp D.sides_disjoint hc ha).elim
      · rfl
    exact unique_side (tag_spec A q hx) (hs hx)

/-- The count uses the supplied homeomorphism of each open side with the
interior of planar pants and the two cofinal systems of end neighborhoods. -/
theorem tag_card (A : Collars D) (b : Bool) :
    Fintype.card {q : Fin 3 × Bool // tag A q = b} = 3 := by
  obtain ⟨p⟩ := D.pants b
  obtain ⟨e, _⟩ := ends_equiv (actualEnds A b) (pullback planarEnds p)
  let f : {q : Fin 3 × Bool // tag A q = b} ≃ Adjacent A b :=
    { toFun := fun q => ⟨q.val, (tag_iff A q.val b).mp q.property⟩
      invFun := fun q => ⟨q.val, (tag_iff A q.val b).mpr q.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact (Fintype.card_congr (f.trans e)).trans (Fintype.card_fin 3)

/-- A graph edge between the two vertices, as opposed to a loop. -/
def Mixed (A : Collars D) (i : Fin 3) : Prop :=
  tag A (i, false) ≠ tag A (i, true)

private def weight (t f : Bool) : ℕ :=
  (if t = true then 1 else 0) + (if f = true then 1 else 0)

/-- A three-edge graph with three ends at the true vertex has either one
or three nonloop edges. The finite check is over six booleans only. -/
private theorem six_signs :
    ∀ a b c d e f : Bool, weight a b + weight c d + weight e f = 3 →
      (b ≠ a ∧ d ≠ c ∧ f ≠ e) ∨
      (b ≠ a ∧ ¬ (d ≠ c) ∧ ¬ (f ≠ e)) ∨
      (¬ (b ≠ a) ∧ d ≠ c ∧ ¬ (f ≠ e)) ∨
      (¬ (b ≠ a) ∧ ¬ (d ≠ c) ∧ f ≠ e) := by
  decide +kernel

private theorem split_three (P : Fin 3 → Prop)
    (h : (P 0 ∧ P 1 ∧ P 2) ∨
      (P 0 ∧ ¬ P 1 ∧ ¬ P 2) ∨
      (¬ P 0 ∧ P 1 ∧ ¬ P 2) ∨
      (¬ P 0 ∧ ¬ P 1 ∧ P 2)) :
    (∀ i, P i) ∨ ∃ j : Fin 3, ∀ i, P i ↔ i = j := by
  rcases h with ⟨h₀, h₁, h₂⟩ | ⟨h₀, h₁, h₂⟩ | ⟨h₀, h₁, h₂⟩ | ⟨h₀, h₁, h₂⟩
  · left
    intro i
    fin_cases i <;> assumption
  · right
    refine ⟨0, ?_⟩
    intro i
    fin_cases i <;> simp [h₀, h₁, h₂]
  · right
    refine ⟨1, ?_⟩
    intro i
    fin_cases i <;> simp [h₀, h₁, h₂]
  · right
    refine ⟨2, ?_⟩
    intro i
    fin_cases i <;> simp [h₀, h₁, h₂]

/-- Theta or dumbbell for the actual labeled cuffs. -/
theorem mixed_cases (A : Collars D) :
    (∀ i, Mixed A i) ∨ ∃ j : Fin 3, ∀ i, Mixed A i ↔ i = j := by
  have hc := tag_card A true
  rw [Fintype.card_subtype, Finset.card_eq_sum_ones, Finset.sum_filter,
    Fintype.sum_prod_type, Fin.sum_univ_three] at hc
  apply split_three (Mixed A)
  refine six_signs (tag A (0, true)) (tag A (0, false))
    (tag A (1, true)) (tag A (1, false)) (tag A (2, true)) (tag A (2, false)) ?_
  simpa only [weight, Fintype.sum_bool, Nat.add_comm] using hc

end Bolza.PaperSkeleton.BersDraft.Incidence
