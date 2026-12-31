/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import TauCeti.Data.Set.Card
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.YangYau.DegreeEnergyCount

open Function MeasureTheory Set
open scoped ENNReal

private theorem encard_piece {M N : Type*} {f : M → N} {s : Set M}
    (hf : InjOn f s) (y : N) :
    ((s ∩ f ⁻¹' {y}).encard : ℝ≥0∞) = (f '' s).indicator 1 y := by
  rw [hf.encard_inter_preimage_singleton y]
  by_cases h : y ∈ f '' s <;> simp [h]

/-- Each injective piece contributes one precisely at the points in its image.
The sum over disjoint source pieces counts the entire fibre of the union. -/
theorem tsum_image_indicator_eq_encard {M N : Type*} {f : M → N} (D : ℕ → Set M)
    (hd : Pairwise (Disjoint on D)) (hi : ∀ n, InjOn f (D n)) (y : N) :
    (∑' n, (f '' D n).indicator (1 : N → ℝ≥0∞) y) =
      (((⋃ n, D n) ∩ f ⁻¹' {y}).encard : ℝ≥0∞) := by
  let A := fun n => D n ∩ f ⁻¹' {y}
  have hA : Pairwise (Disjoint on A) := fun i j hij =>
    (hd hij).mono inter_subset_left inter_subset_left
  rw [iUnion_inter, ← ENNReal.tsum_set_one, tsum_iUnion_eq_tsum (fun _ : M => (1 : ℝ≥0∞)) A hA]
  apply tsum_congr
  intro n
  rw [ENNReal.tsum_set_one, encard_piece (hi n) y]

end Bolza.PaperSkeleton.YangYau.DegreeEnergyCount
