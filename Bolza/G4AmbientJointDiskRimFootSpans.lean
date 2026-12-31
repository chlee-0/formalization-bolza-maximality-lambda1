/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.MetricPants.PlanarCrosscutExhaustion.Domain
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.G4AmbientJointDiskRimFootSpans

open Set Metric

private theorem small_positive_radius (ε : ℝ) (hε : 0 < ε) :
    ∃ d : ℝ, 0 < d ∧ d < 1 ∧ d < ε := by
  refine ⟨min (1 / 2) (ε / 2), lt_min (by linarith) (half_pos hε), ?_, ?_⟩
  · exact (min_le_left _ _).trans_lt (by linarith)
  · exact (min_le_right _ _).trans_lt (half_lt_self hε)

/-- Choose a mark on the outgoing arm and retain its whole initial
closed span inside the window at the inner foot. -/
theorem exists_initial_span {x y : ℂ} (p : Path x y) {W : Set ℂ}
    (hW : IsOpen W) (hx : x ∈ W) :
    ∃ s : unitInterval, 0 < s ∧ s < 1 ∧ p '' Icc 0 s ⊆ W := by
  have h₀ : (0 : unitInterval) ∈ p ⁻¹' W := by
    change p 0 ∈ W
    rwa [p.source]
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (hW.preimage p.continuous) 0 h₀
  obtain ⟨d, hd, hd₁, hdε⟩ := small_positive_radius ε hε
  let s : unitInterval := ⟨d, hd.le, hd₁.le⟩
  refine ⟨s, hd, hd₁, ?_⟩
  rintro z ⟨t, ht, rfl⟩
  change t ∈ p ⁻¹' W
  apply hball
  change dist (t : ℝ) (0 : ℝ) < ε
  rw [Real.dist_eq, sub_zero, abs_of_nonneg t.property.1]
  have htd : (t : ℝ) ≤ d := ht.2
  exact htd.trans_lt hdε

/-- Read the same short closed span when the arm is directed towards
its inner foot. -/
theorem exists_final_span {x y : ℂ} (p : Path x y) {W : Set ℂ}
    (hW : IsOpen W) (hy : y ∈ W) :
    ∃ s : unitInterval, 0 < s ∧ s < 1 ∧ p '' Icc s 1 ⊆ W := by
  have h₁ : (1 : unitInterval) ∈ p ⁻¹' W := by
    change p 1 ∈ W
    rwa [p.target]
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (hW.preimage p.continuous) 1 h₁
  obtain ⟨d, hd, hd₁, hdε⟩ := small_positive_radius ε hε
  have hs₀ : 0 < 1 - d := sub_pos.mpr hd₁
  have hs₁ : 1 - d < 1 := sub_lt_self 1 hd
  let s : unitInterval := ⟨1 - d, hs₀.le, hs₁.le⟩
  refine ⟨s, hs₀, hs₁, ?_⟩
  rintro z ⟨t, ht, rfl⟩
  change t ∈ p ⁻¹' W
  apply hball
  change dist (t : ℝ) (1 : ℝ) < ε
  rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr t.property.2)]
  have ht' : 1 - d ≤ (t : ℝ) := ht.1
  linarith

end Bolza.G4AmbientJointDiskRimFootSpans
