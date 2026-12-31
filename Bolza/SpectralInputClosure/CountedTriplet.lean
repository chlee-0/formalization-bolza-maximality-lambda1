/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Card
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Linarith
import Lean.Elab.Tactic.Omega

/-!
# Counting the first three positive eigenvalues

The spectrum is a nondecreasing sequence `e`. Its initial entry `e 0`
is the constant mode. A repeated eigenvalue has a separate index for
each occurrence.

For a positive value `κ`, the hypothesis `hm` states that at least three
indices have value `κ`. Monotonicity gives `e 3 ≤ κ`. If also `κ < e 4`,
all occurrences of `κ` lie among indices one, two and three.
The theorem `identify_triplet` gives equality at these three indices
and proves that the multiplicity is exactly three.

Applications supply the multiplicity estimate and the fourth-slot
bound for their counted spectrum.
-/

noncomputable section
set_option autoImplicit false

namespace Bolza.SpectralInputClosure.CountedTriplet

/-- Three positive scalar slots at one value force the third slot below it.
The finite comparison also handles any possible eigenvalues below that value. -/
theorem third_le_of_multiplicity {e : ℕ → ℝ} {κ : ℝ}
    (he : Monotone e) (h0 : e 0 = 0) (hκ : 0 < κ)
    (hm : 3 ≤ {n | e n = κ}.ncard) : e 3 ≤ κ := by
  by_contra hbad
  have hlt : κ < e 3 := lt_of_not_ge hbad
  have hsub : {n | e n = κ} ⊆ ({1, 2} : Set ℕ) := by
    intro n hn
    change e n = κ at hn
    have hn0 : n ≠ 0 := by
      intro hz
      have hzκ : (0 : ℝ) = κ := by simpa only [hz, h0] using hn
      exact (ne_of_gt hκ) hzκ.symm
    have hn3 : n < 3 := by
      by_contra! hge
      exact (not_le_of_gt hlt) ((he hge).trans_eq hn)
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    omega
  have hle : {n | e n = κ}.ncard ≤ 2 := by
    calc
      _ ≤ ({1, 2} : Set ℕ).ncard := Set.ncard_le_ncard hsub (by simp)
      _ = 2 := Set.ncard_pair (by decide)
  omega

/-- Only the coarse trial cutoff is needed for the scalar five-mode step. -/
theorem third_lt_of_low_multiplicity {e : ℕ → ℝ} {κ : ℝ}
    (he : Monotone e) (h0 : e 0 = 0) (hκ : 0 < κ)
    (hm : 3 ≤ {n | e n = κ}.ncard) (hu : κ < 3.839) :
    e 3 < 3.839 :=
  (third_le_of_multiplicity he h0 hκ hm).trans_lt hu

/-- A positive eigenvalue of multiplicity at least three below the fourth
scalar slot occupies precisely slots 1, 2 and 3. -/
theorem fiber_eq_triplet {e : ℕ → ℝ} {κ : ℝ}
    (he : Monotone e) (h0 : e 0 = 0) (hκ : 0 < κ)
    (hm : 3 ≤ {n | e n = κ}.ncard) (hgap : κ < e 4) :
    {n | e n = κ} = ({1, 2, 3} : Set ℕ) := by
  have hsub : {n | e n = κ} ⊆ ({1, 2, 3} : Set ℕ) := by
    intro n hn
    change e n = κ at hn
    have hn0 : n ≠ 0 := by
      intro hz
      have hzκ : (0 : ℝ) = κ := by simpa only [hz, h0] using hn
      exact (ne_of_gt hκ) hzκ.symm
    have hn4 : n < 4 := by
      by_contra! hge
      exact (not_le_of_gt hgap) ((he hge).trans_eq hn)
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    omega
  have hcard : ({1, 2, 3} : Set ℕ).ncard = 3 := by simp
  have hsize : ({1, 2, 3} : Set ℕ).ncard ≤ {n | e n = κ}.ncard := by
    rw [hcard]
    exact hm
  exact Set.eq_of_subset_of_ncard_le hsub hsize (by simp)

/-- Exact equality of the first three values and exact scalar multiplicity.
The native counted-spectrum multiplicity identity turns the last clause
into the dimension of the entire actual eigenspace. -/
theorem identify_triplet {e : ℕ → ℝ} {κ : ℝ}
    (he : Monotone e) (h0 : e 0 = 0) (hκ : 0 < κ)
    (hm : 3 ≤ {n | e n = κ}.ncard) (hgap : κ < e 4) :
    e 1 = κ ∧ e 2 = κ ∧ e 3 = κ ∧ {n | e n = κ}.ncard = 3 := by
  have hs := fiber_eq_triplet he h0 hκ hm hgap
  refine ⟨?_, ?_, ?_, ?_⟩
  · change (1 : ℕ) ∈ {n | e n = κ}
    rw [hs]
    simp
  · change (2 : ℕ) ∈ {n | e n = κ}
    rw [hs]
    simp
  · change (3 : ℕ) ∈ {n | e n = κ}
    rw [hs]
    simp
  · rw [hs]
    simp

/-- The triplet criterion with `κ < 3.839` and `3.9 < e 4`. -/
theorem identify_low_triplet {e : ℕ → ℝ} {κ : ℝ}
    (he : Monotone e) (h0 : e 0 = 0) (hκ : 0 < κ)
    (hm : 3 ≤ {n | e n = κ}.ncard) (hu : κ < 3.839)
    (h4 : 3.9 < e 4) :
    e 1 = κ ∧ e 2 = κ ∧ e 3 = κ ∧ {n | e n = κ}.ncard = 3 := by
  apply identify_triplet he h0 hκ hm
  linarith only [hu, h4]

/-- A convenient exact multiplicity conclusion at the first counted value. -/
theorem first_ncard_eq_three {e : ℕ → ℝ} {κ : ℝ}
    (he : Monotone e) (h0 : e 0 = 0) (hκ : 0 < κ)
    (hm : 3 ≤ {n | e n = κ}.ncard) (hgap : κ < e 4) :
    {n | e n = e 1}.ncard = 3 := by
  obtain ⟨h1, _, _, hc⟩ := identify_triplet he h0 hκ hm hgap
  simpa only [h1] using hc

end Bolza.SpectralInputClosure.CountedTriplet
