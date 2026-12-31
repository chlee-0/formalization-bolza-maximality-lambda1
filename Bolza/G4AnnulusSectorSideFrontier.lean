/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartFermi
public import Mathlib.Topology.UnitInterval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.G4AnnulusSectorSideFrontier

open Set Metric
open ThinPartFermi (Plane)

private theorem vertical_test_mem (x : Plane) {ε δ : ℝ}
    (hε : 0 < ε) (hδ : |δ| < ε) :
    (x.1, x.2 + δ) ∈ ball x ε := by
  rw [Metric.mem_ball, Prod.dist_eq, dist_self, Real.dist_eq]
  have he : x.2 + δ - x.2 = δ := by linarith
  rw [he, max_lt_iff]
  exact ⟨hε, hδ⟩

/-- A point on a lower supporting line of a sector is on its frontier. -/
theorem mem_frontier_of_vertical_lower_bound {S : Set Plane} {a b : ℝ} {x : Plane}
    (hx : x ∈ S) (hS : ∀ z ∈ S, a * z.1 + b ≤ z.2) (he : a * x.1 + b = x.2) :
    x ∈ frontier S := by
  refine ⟨subset_closure hx, ?_⟩
  intro hi
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hi)
  have hδ : |-(ε / 2)| < ε := by rw [abs_neg, abs_of_pos (half_pos hε)]; linarith
  have hz := hS _ (interior_subset (hball (vertical_test_mem x hε hδ)))
  change a * x.1 + b ≤ x.2 + -(ε / 2) at hz
  linarith

/-- A point on an upper supporting line of a sector is on its frontier. -/
theorem mem_frontier_of_vertical_upper_bound {S : Set Plane} {a b : ℝ} {x : Plane}
    (hx : x ∈ S) (hS : ∀ z ∈ S, z.2 ≤ a * z.1 + b) (he : x.2 = a * x.1 + b) :
    x ∈ frontier S := by
  refine ⟨subset_closure hx, ?_⟩
  intro hi
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hi)
  have hδ : |ε / 2| < ε := by rw [abs_of_pos (half_pos hε)]; linarith
  have hz := hS _ (interior_subset (hball (vertical_test_mem x hε hδ)))
  change x.2 + ε / 2 ≤ a * x.1 + b at hz
  linarith

/-- The angular ends of the normalized filled and capped sectors
remain on the frontier for the whole closed radial side. This applies
also when compression collapses the capped sector's inner interval. -/
theorem normalized_radial_side_mem_frontier
    (g : unitInterval → unitInterval) (capped : Bool) (S : Set Plane)
    (hS : S = if capped then
      {x | x.1 ∈ unitInterval ∧ (1 - x.1) * (g 0).val ≤ x.2 ∧ x.2 ≤ x.1 + (1 - x.1) * (g 1).val}
      else {x | 0 ≤ x.2 ∧ x.2 ≤ x.1 ∧ x.1 ≤ 1})
    (x : S) (t u : unitInterval) (ht : x.val.1 = t.val)
    (hu : u = 0 ∨ u = 1)
    (hv : x.val.2 = if capped then t.val * u.val + (1 - t.val) * (g u).val else t.val * u.val) :
    x.val ∈ frontier S := by
  cases capped
  · have hmem (y : Plane) (hy : y ∈ S) : 0 ≤ y.2 ∧ y.2 ≤ y.1 := by
      rw [hS] at hy
      change 0 ≤ y.2 ∧ y.2 ≤ y.1 ∧ y.1 ≤ 1 at hy
      exact ⟨hy.1, hy.2.1⟩
    rcases hu with rfl | rfl
    · apply mem_frontier_of_vertical_lower_bound (a := 0) (b := 0) x.property
      · intro y hy
        simpa only [zero_mul, zero_add] using (hmem y hy).1
      · rw [hv]
        change (0 : ℝ) * x.val.1 + 0 = t.val * 0
        ring
    · apply mem_frontier_of_vertical_upper_bound (a := 1) (b := 0) x.property
      · intro y hy
        simpa only [one_mul, add_zero] using (hmem y hy).2
      · rw [hv, ht]
        change t.val * 1 = 1 * t.val + 0
        ring
  · have hmem (y : Plane) (hy : y ∈ S) :
        (1 - y.1) * (g 0).val ≤ y.2 ∧ y.2 ≤ y.1 + (1 - y.1) * (g 1).val := by
      rw [hS] at hy
      change y.1 ∈ unitInterval ∧ (1 - y.1) * (g 0).val ≤ y.2 ∧
        y.2 ≤ y.1 + (1 - y.1) * (g 1).val at hy
      exact hy.2
    rcases hu with rfl | rfl
    · apply mem_frontier_of_vertical_lower_bound (a := -(g 0).val) (b := (g 0).val) x.property
      · intro y hy
        have h := (hmem y hy).1
        linarith only [h]
      · rw [hv, ht]
        change -(g 0).val * t.val + (g 0).val =
          t.val * 0 + (1 - t.val) * (g 0).val
        ring
    · apply mem_frontier_of_vertical_upper_bound (a := 1 - (g 1).val) (b := (g 1).val) x.property
      · intro y hy
        have h := (hmem y hy).2
        linarith only [h]
      · rw [hv, ht]
        change t.val * 1 + (1 - t.val) * (g 1).val =
          (1 - (g 1).val) * t.val + (g 1).val
        ring

end Bolza.G4AnnulusSectorSideFrontier
