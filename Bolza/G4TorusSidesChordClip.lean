/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.G4TorusSidesCrosscutTrim
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.G4TorusSidesChordClip

open Set Metric TauCeti

private theorem chord_dist {a b : ℂ} (v u : unitInterval) :
    dist ((Path.segment a b) v) ((Path.segment a b) u) =
      |(v : ℝ) - (u : ℝ)| * dist a b := by
  rw [Path.segment_apply, Path.segment_apply, dist_lineMap_lineMap, Real.dist_eq]

private theorem parameter_mem_of_clip {a b : ℂ} (hne : a ≠ b) {s u t : unitInterval} {r : ℝ}
    (hsu : s < u) (hut : u < t)
    (hs : dist ((Path.segment a b) s) ((Path.segment a b) u) = r)
    (ht : dist ((Path.segment a b) t) ((Path.segment a b) u) = r) (v : unitInterval) :
    (Path.segment a b) v ∈ closedBall ((Path.segment a b) u) r ↔ v ∈ Icc s t := by
  have hd := dist_pos.mpr hne
  have hs₀ : (s : ℝ) - (u : ℝ) ≤ 0 := sub_nonpos.mpr hsu.le
  have ht₀ : 0 ≤ (t : ℝ) - (u : ℝ) := sub_nonneg.mpr hut.le
  rw [chord_dist, abs_of_nonpos hs₀, neg_sub] at hs
  rw [chord_dist, abs_of_nonneg ht₀] at ht
  have hsl : (u : ℝ) - (s : ℝ) = r / dist a b := (eq_div_iff hd.ne').mpr hs
  have htr : (t : ℝ) - (u : ℝ) = r / dist a b := (eq_div_iff hd.ne').mpr ht
  rw [mem_closedBall, chord_dist, ← le_div_iff₀ hd, abs_le]
  change (-(r / dist a b) ≤ (v : ℝ) - (u : ℝ) ∧
    (v : ℝ) - (u : ℝ) ≤ r / dist a b) ↔ (s : ℝ) ≤ (v : ℝ) ∧ (v : ℝ) ≤ (t : ℝ)
  constructor <;> rintro ⟨h₀, h₁⟩ <;> exact ⟨by linarith [hsl], by linarith [htr]⟩

/-- For a straight chord, the crosscut between the first and last
contacts accounts for every point of the trace in the closed disk. -/
theorem exists_full_chord_clip {a b : ℂ} (hne : a ≠ b) (u : unitInterval) {r : ℝ} (hr : 0 < r)
    (h₀ : r ≤ dist ((Path.segment a b) 0) ((Path.segment a b) u))
    (h₁ : r ≤ dist ((Path.segment a b) 1) ((Path.segment a b) u)) :
    ∃ s t : unitInterval, s < u ∧ u < t ∧
      ((Path.segment a b).subpath s t).IsCrosscut (ball ((Path.segment a b) u) r) ∧
      range ((Path.segment a b).subpath s t) =
        range (Path.segment a b) ∩ closedBall ((Path.segment a b) u) r := by
  let q := Path.segment a b
  obtain ⟨s, t, hs, ht, hcut⟩ :=
    G4TorusSidesCrosscutTrim.exists_subpath_crosscut q (Path.segment_injective_of_ne hne) u hr h₀ h₁
  obtain ⟨_, hsa, hta, _⟩ := Path.isCrosscut_def.mp hcut
  rw [frontier_ball (q u) hr.ne'] at hsa hta
  have hs' : dist (q s) (q u) = r := mem_sphere.mp hsa
  have ht' : dist (q t) (q u) = r := mem_sphere.mp hta
  refine ⟨s, t, hs, ht, hcut, ?_⟩
  change range (q.subpath s t) = range q ∩ closedBall (q u) r
  rw [Path.range_subpath_of_le q s t (hs.trans ht).le]
  apply Subset.antisymm
  · rintro _ ⟨v, hv, rfl⟩
    exact ⟨mem_range_self v, (parameter_mem_of_clip hne hs ht hs' ht' v).mpr hv⟩
  · rintro _ ⟨⟨v, rfl⟩, hv⟩
    exact ⟨v, (parameter_mem_of_clip hne hs ht hs' ht' v).mp hv, rfl⟩

end Bolza.G4TorusSidesChordClip
