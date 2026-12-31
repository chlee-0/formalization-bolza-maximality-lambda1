/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.MetricPants.ActualPlanarSeamsBase
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Tactic.FinCases

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.MetricPants.ActualPlanarSeamsRelabel

open Set
open MetricPants.ActualPlanarSeamsBase MetricPants.PlanarCrosscutExhaustion.Inputs

private theorem orientation_table (x y z : Fin 3) :
    x ≠ y → y ≠ z → z ≠ x →
      (y = x + 1 ∧ z = y + 1 ∧ x = z + 1) ∨ (y = x - 1 ∧ z = y - 1 ∧ x = z - 1) := by
  fin_cases x <;> fin_cases y <;> fin_cases z <;> decide +kernel

theorem cyclic_or_reverse (k : Equiv.Perm (Fin 3)) :
    (∀ i, k (i + 1) = k i + 1) ∨ (∀ i, k (i + 1) = k i - 1) := by
  have h₀₁ : (0 : Fin 3) ≠ 1 := by decide +kernel
  have h₁₂ : (1 : Fin 3) ≠ 2 := by decide +kernel
  have h₂₀ : (2 : Fin 3) ≠ 0 := by decide +kernel
  rcases orientation_table (k 0) (k 1) (k 2)
    (fun h => h₀₁ (k.injective h)) (fun h => h₁₂ (k.injective h))
    (fun h => h₂₀ (k.injective h)) with h | h
  · refine Or.inl (fun i => ?_)
    fin_cases i
    · exact h.1
    · exact h.2.1
    · exact h.2.2
  · refine Or.inr (fun i => ?_)
    fin_cases i
    · exact h.1
    · exact h.2.1
    · exact h.2.2

variable {C C' : Fin 3 → Set ℂ} {U : Set ℂ}

private theorem relabel_forward (B : Cycle C U) (k : Equiv.Perm (Fin 3))
    (hC : ∀ i, C (k i) = C' i) (hk : ∀ i, k (i + 1) = k i + 1) :
    ∃ O : Cycle C' U,
      (∀ i, ({O.entry i, O.exit i} : Set ℂ) = {B.entry (k i), B.exit (k i)}) ∧
      (∀ i bit, range ((O.cuff i).arc bit) = range ((B.cuff (k i)).arc bit)) ∧
      ∀ i, range (O.seam i).path = range (B.seam (k i)).path := by
  let p (i : Fin 3) := castSeam rfl (congrArg B.entry (hk i)) (B.seam (k i))
  have hr (i : Fin 3) : range (p i).path = range (B.seam (k i)).path := range_castSeam _ _ _
  refine ⟨⟨B.entry ∘ k, B.exit ∘ k, fun i => castCuff (hC i) (B.cuff (k i)),
      p, fun i => B.feet_ne (k i), ?_⟩, fun _ => rfl, fun _ _ => range_castCuff _ _ _, hr⟩
  intro i j hij
  rw [hr, hr]
  exact B.disjoint (fun h => hij (k.injective h))

private theorem relabel_reverse (B : Cycle C U) (k : Equiv.Perm (Fin 3))
    (hC : ∀ i, C (k i) = C' i) (hk : ∀ i, k (i + 1) = k i - 1) :
    ∃ (O : Cycle C' U) (σ : Equiv.Perm (Fin 3)),
      (∀ i, ({O.entry i, O.exit i} : Set ℂ) = {B.entry (k i), B.exit (k i)}) ∧
      (∀ i bit, range ((O.cuff i).arc bit) = range ((B.cuff (k i)).arc bit)) ∧
      ∀ i, range (O.seam i).path = range (B.seam (σ i)).path := by
  let σ : Equiv.Perm (Fin 3) :=
    ⟨fun i => k i - 1, fun j => k.symm (j + 1),
      fun i => by
        change k.symm (k i - 1 + 1) = i
        rw [sub_add_cancel, k.symm_apply_apply],
      fun j => by
        change k (k.symm (j + 1)) - 1 = j
        rw [k.apply_symm_apply, add_sub_cancel_right]⟩
  have h₀ (i : Fin 3) : B.entry (k i) = B.entry (σ i + 1) := by
    change B.entry (k i) = B.entry (k i - 1 + 1)
    rw [sub_add_cancel]
  let p (i : Fin 3) :=
    castSeam (h₀ i) (congrArg B.exit (hk i)) (reverseSeam (B.seam (σ i)))
  have hr (i : Fin 3) : range (p i).path = range (B.seam (σ i)).path :=
    (range_castSeam _ _ _).trans (Path.symm_range _)
  let c (i : Fin 3) := castCuff (hC i) (reverseCuff (B.cuff (k i)))
  have hc (i : Fin 3) (bit : Bool) :
      range ((c i).arc bit) = range ((B.cuff (k i)).arc bit) :=
    (range_castCuff _ _ _).trans (Path.symm_range _)
  refine ⟨⟨B.exit ∘ k, B.entry ∘ k, c, p, fun i => (B.feet_ne (k i)).symm, ?_⟩, σ,
    fun _ => pair_comm _ _, hc, hr⟩
  intro i j hij
  rw [hr, hr]
  exact B.disjoint (fun h => hij (σ.injective h))

/-- Preserve the signed cuff labels even when the two cyclic orders have opposite orientations. -/
theorem relabel_cycle (B : Cycle C U) (k : Equiv.Perm (Fin 3))
    (hC : ∀ i, C (k i) = C' i) :
    ∃ (O : Cycle C' U) (σ : Equiv.Perm (Fin 3)),
      (∀ i, ({O.entry i, O.exit i} : Set ℂ) = {B.entry (k i), B.exit (k i)}) ∧
      (∀ i bit, range ((O.cuff i).arc bit) = range ((B.cuff (k i)).arc bit)) ∧
      ∀ i, range (O.seam i).path = range (B.seam (σ i)).path := by
  rcases cyclic_or_reverse k with hk | hk
  · obtain ⟨O, hf, hc, hs⟩ := relabel_forward B k hC hk
    exact ⟨O, k, hf, hc, hs⟩
  · exact relabel_reverse B k hC hk

end Bolza.PaperSkeleton.MetricPants.ActualPlanarSeamsRelabel
