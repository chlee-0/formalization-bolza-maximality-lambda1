/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.CutMeshPlanarNormalChordNeighborhoods

open Set Metric Topology

private theorem common_positive_radius {ι : Type*} [Finite ι] (r : ι → ℝ) (hr : ∀ i, 0 < r i) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 / 2 ∧ ∀ i, δ < r i := by
  classical
  letI radiusFintype : Fintype ι := Fintype.ofFinite ι
  let values : Finset ℝ := insert (1 / 2) (Finset.univ.image r)
  have hhalf : (1 / 2 : ℝ) ∈ values := Finset.mem_insert_self _ _
  have hn : values.Nonempty := ⟨_, hhalf⟩
  let d := values.min' hn
  have hmem : d ∈ values := Finset.min'_mem _ _
  have hd : 0 < d := by
    change d ∈ insert (1 / 2) (Finset.univ.image r) at hmem
    rcases Finset.mem_insert.mp hmem with he | he
    · rw [he]
      norm_num
    · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp he
      rw [← hi]
      exact hr i
  have hh : d ≤ 1 / 2 := Finset.min'_le _ _ hhalf
  refine ⟨d / 2, by linarith, by linarith, fun i => ?_⟩
  have hi : r i ∈ values := Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)
  have hle : d ≤ r i := Finset.min'_le _ _ hi
  linarith

private theorem chord_compact (p q : ℂ) : IsCompact (segment ℝ p q) := by
  rw [segment_eq_image]
  exact isCompact_Icc.image
    (((continuous_const.sub continuous_id).smul continuous_const).add (continuous_id.smul continuous_const))

/-- One radius separates all of a finite family of disjoint compact chords. -/
theorem exists_disjoint_chord_neighborhoods {ι : Type*} [Finite ι] (p q : ι → ℂ)
    (hdis : Pairwise fun i j => Disjoint (segment ℝ (p i) (q i)) (segment ℝ (p j) (q j))) :
    ∃ ε : ℝ, 0 < ε ∧
      Pairwise fun i j => Disjoint (thickening ε (segment ℝ (p i) (q i)))
        (thickening ε (segment ℝ (p j) (q j))) := by
  classical
  let chord (i : ι) := segment ℝ (p i) (q i)
  have hsep (z : {k : ι × ι // k.1 ≠ k.2}) :
      ∃ ε : ℝ, 0 < ε ∧ Disjoint (thickening ε (chord z.val.1)) (thickening ε (chord z.val.2)) :=
    (hdis z.property).exists_thickenings (chord_compact _ _) (chord_compact _ _).isClosed
  choose r hr hrd using hsep
  obtain ⟨ε, hε, _, hbound⟩ := common_positive_radius r hr
  refine ⟨ε, hε, ?_⟩
  intro i j hij
  let z : {k : ι × ι // k.1 ≠ k.2} := ⟨(i, j), hij⟩
  exact (hrd z).mono (thickening_mono (hbound z).le _) (thickening_mono (hbound z).le _)

/-- A smaller common radius keeps even the closed neighborhoods disjoint. -/
theorem exists_disjoint_closed_chord_neighborhoods {ι : Type*} [Finite ι] (p q : ι → ℂ)
    (hdis : Pairwise fun i j => Disjoint (segment ℝ (p i) (q i)) (segment ℝ (p j) (q j))) :
    ∃ ε : ℝ, 0 < ε ∧
      Pairwise fun i j => Disjoint (cthickening ε (segment ℝ (p i) (q i)))
        (cthickening ε (segment ℝ (p j) (q j))) := by
  obtain ⟨ε, hε, hd⟩ := exists_disjoint_chord_neighborhoods p q hdis
  refine ⟨ε / 2, half_pos hε, ?_⟩
  intro i j hij
  exact (hd hij).mono (cthickening_subset_thickening' hε (half_lt_self hε) _)
    (cthickening_subset_thickening' hε (half_lt_self hε) _)

/-- A single closed parameter window fits both banks of every chord inside
the chosen open neighborhoods. The center and the trimming radius are the
same for both parameterizations. -/
theorem exists_common_chord_windows {ι X : Type*} [Finite ι] [MetricSpace X]
    (p q : ι → X → ℂ) (z : X) (hp : ∀ i, ContinuousAt (p i) z) (hq : ∀ i, ContinuousAt (q i) z)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 / 2 ∧
      ∀ i, p i '' closedBall z δ ∪ q i '' closedBall z δ ⊆
        thickening ε (segment ℝ (p i z) (q i z)) := by
  classical
  have hclose (i : ι) :
      ∃ ρ : ℝ, 0 < ρ ∧ ∀ x, dist x z < ρ →
        dist (p i x) (p i z) < ε ∧ dist (q i x) (q i z) < ε := by
    obtain ⟨α, hα, hαp⟩ := Metric.continuousAt_iff.mp (hp i) ε hε
    obtain ⟨β, hβ, hβq⟩ := Metric.continuousAt_iff.mp (hq i) ε hε
    exact ⟨min α β, lt_min hα hβ, fun x hx =>
      ⟨hαp (hx.trans_le (min_le_left _ _)), hβq (hx.trans_le (min_le_right _ _))⟩⟩
  choose r hr hrd using hclose
  obtain ⟨δ, hδ, hsmall, hbound⟩ := common_positive_radius r hr
  refine ⟨δ, hδ, hsmall, ?_⟩
  intro i x hx
  rcases hx with ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩
  · apply ball_subset_thickening (left_mem_segment ℝ (p i z) (q i z)) ε
    exact (hrd i y ((mem_closedBall.mp hy).trans_lt (hbound i))).1
  · apply ball_subset_thickening (right_mem_segment ℝ (p i z) (q i z)) ε
    exact (hrd i y ((mem_closedBall.mp hy).trans_lt (hbound i))).2

end Bolza.CutMeshPlanarNormalChordNeighborhoods
