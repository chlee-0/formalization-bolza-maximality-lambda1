/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.GluedCurve
public import Mathlib.Topology.MetricSpace.ProperSpace.Lemmas

@[expose] public section
noncomputable section
namespace Bolza.CurveTopology
open Complex Topology
open scoped Topology
open GluedCurve

/-- A bounded affine piece in the actual curve subspace. -/
def piece : Set Affine := {p | ‖p.val.1‖ ≤ 1}

theorem curve_closed : IsClosed {p : ℂ × ℂ | InfinityChart.curve p} :=
  isClosed_eq (continuous_snd.pow 2) ((continuous_fst.pow 5).sub continuous_fst)

theorem bounded_y (p : Affine) (hx : ‖p.val.1‖ ≤ 1) : ‖p.val.2‖ ≤ 2 := by
  have he : ‖p.val.2‖ ^ 2 = ‖p.val.1 ^ 5 - p.val.1‖ := by
    have hp : p.val.2 ^ 2 = p.val.1 ^ 5 - p.val.1 := p.property
    rw [← hp, norm_pow]
  have hpow : ‖p.val.1‖ ^ 5 ≤ 1 := pow_le_one₀ (norm_nonneg _) hx
  have htri := norm_sub_le (p.val.1 ^ 5) p.val.1
  rw [norm_pow] at htri
  nlinarith [norm_nonneg p.val.2]

theorem compact_piece : IsCompact piece := by
  have him : (Subtype.val '' piece : Set (ℂ × ℂ)) =
      {p | InfinityChart.curve p ∧ ‖p.1‖ ≤ 1} := by
    ext p
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact ⟨q.property, hq⟩
    · rintro ⟨hp, hx⟩
      exact ⟨⟨p, hp⟩, hx, rfl⟩
  rw [Subtype.isCompact_iff, him]
  have hc : IsCompact ((Metric.closedBall (0 : ℂ) 1) ×ˢ (Metric.closedBall (0 : ℂ) 2)) :=
    (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  apply hc.of_isClosed_subset (curve_closed.inter (isClosed_le continuous_fst.norm continuous_const))
  intro p hp
  have hxp := hp.2
  change ‖p.1‖ ≤ 1 at hxp
  have hy := bounded_y ⟨p, hp.1⟩ hxp
  exact ⟨by change dist p.1 0 ≤ 1; rw [dist_zero_right]; exact hxp,
    by change dist p.2 0 ≤ 2; rw [dist_zero_right]; exact hy⟩

theorem overlap_forward_base (a : affineOverlap) :
    (overlapHomeomorph a).val.val.1 = 1 / a.val.val.1 := rfl

theorem overlap_backward_base (a : affineOverlap) :
    (overlapHomeomorph.symm a).val.val.1 = 1 / a.val.val.1 := rfl

/-- A point with nonzero base coordinate can be represented in the other copy. -/
theorem swap_copy (i : Bool) (a : Affine) (hx : a.val.1 ≠ 0) :
    ∃ b : Affine, inclusion (!i) b = inclusion i a ∧ b.val.1 = 1 / a.val.1 := by
  let p : affineOverlap := ⟨a, hx⟩
  cases i
  · exact ⟨(overlapHomeomorph p).val, (glued_overlap p).symm, overlap_forward_base p⟩
  · refine ⟨(overlapHomeomorph.symm p).val, ?_, overlap_backward_base p⟩
    change inclusion false (overlapHomeomorph.symm p).val = inclusion true p.val
    simpa only [Homeomorph.apply_symm_apply] using glued_overlap (overlapHomeomorph.symm p)

/-- The two bounded affine pieces cover the actual glued space. -/
theorem piece_cover (p : Space) : ∃ (i : Bool) (a : Affine), a ∈ piece ∧ inclusion i a = p := by
  obtain ⟨i, a, ha⟩ := inclusion_cover p
  by_cases hx : ‖a.val.1‖ ≤ 1
  · exact ⟨i, a, hx, ha⟩
  · have hn : a.val.1 ≠ 0 := by intro h; simp only [h, norm_zero] at hx; norm_num at hx
    obtain ⟨b, hb, he⟩ := swap_copy i a hn
    refine ⟨!i, b, ?_, hb.trans ha⟩
    change ‖b.val.1‖ ≤ 1
    rw [he, norm_div, norm_one]
    exact (div_le_one (by have := norm_nonneg a.val.1; linarith)).2 (le_of_lt (lt_of_not_ge hx))

theorem compact_space : CompactSpace Space := by
  have hcover : inclusion false '' piece ∪ inclusion true '' piece = Set.univ := by
    apply Set.eq_univ_of_forall
    intro p
    obtain ⟨i, a, ha, rfl⟩ := piece_cover p
    cases i
    · exact Or.inl ⟨a, ha, rfl⟩
    · exact Or.inr ⟨a, ha, rfl⟩
  have hc := (compact_piece.image (inclusion_openEmbedding false).continuous).union
    (compact_piece.image (inclusion_openEmbedding true).continuous)
  rw [hcover] at hc
  exact isCompact_univ_iff.mp hc

attribute [instance] compact_space

set_option backward.isDefEq.respectTransparency false in
/-- Every cross-copy identification obeys the actual reciprocal base equation. -/
theorem cross_product (a b : Affine) (he : inclusion false a = inclusion true b) : a.val.1 * b.val.1 = 1 := by
  obtain ⟨p, ha, hb⟩ := (data.ι_eq_iff_rel false true a b).1 he
  change p.val = a at ha
  change (overlapHomeomorph p).val = b at hb
  have hn : p.val.val.1 ≠ 0 := p.property
  rw [← ha, ← hb, overlap_forward_base]
  field_simp [hn]

/-- Open radius neighborhoods in the two actual affine images. -/
def radiusSet (i : Bool) (R : ℝ) : Set Space := inclusion i '' {a : Affine | ‖a.val.1‖ < R}

theorem radius_open (i : Bool) (R : ℝ) : IsOpen (radiusSet i R) :=
  (inclusion_openEmbedding i).isOpenMap _
    (isOpen_lt (continuous_fst.comp continuous_subtypeVal).norm continuous_const)

theorem radius_disjoint (R : ℝ) (hR : 0 < R) : Disjoint (radiusSet false R) (radiusSet true (1 / R)) := by
  apply Set.disjoint_left.2
  intro p hp hq
  obtain ⟨a, ha, hap⟩ := hp
  obtain ⟨b, hb, hbp⟩ := hq
  have he := cross_product a b (hap.trans hbp.symm)
  have hn : ‖a.val.1‖ * ‖b.val.1‖ = 1 := by
    have h := congrArg norm he
    simpa only [norm_mul, norm_one] using h
  have hbr : ‖b.val.1‖ * R < 1 := (lt_div_iff₀ hR).mp hb
  have hle := mul_le_mul_of_nonneg_right (le_of_lt ha) (norm_nonneg b.val.1)
  nlinarith

theorem separate_infinity (a : Affine) :
    ∃ u v : Set Space, IsOpen u ∧ IsOpen v ∧ inclusion false a ∈ u ∧ infinity ∈ v ∧ Disjoint u v := by
  let R : ℝ := ‖a.val.1‖ + 1
  have hR : 0 < R := by dsimp [R]; linarith [norm_nonneg a.val.1]
  refine ⟨radiusSet false R, radiusSet true (1 / R), radius_open _ _, radius_open _ _,
    ⟨a, ?_, rfl⟩, ?_, radius_disjoint R hR⟩
  · change ‖a.val.1‖ < ‖a.val.1‖ + 1
    linarith
  · refine ⟨⟨(0, 0), by norm_num [InfinityChart.curve]⟩, ?_, rfl⟩
    change ‖(0 : ℂ)‖ < 1 / R
    simpa only [norm_zero] using one_div_pos.mpr hR

theorem hausdorff_space : T2Space Space := by
  constructor
  intro p q hpq
  rcases point_cases p with hp | rfl
  · obtain ⟨a, rfl⟩ := hp
    rcases point_cases q with hq | rfl
    · obtain ⟨b, rfl⟩ := hq
      exact separated_by_isOpenEmbedding (inclusion_openEmbedding false) (ne_of_apply_ne _ hpq)
    · exact separate_infinity a
  · rcases point_cases q with hq | rfl
    · obtain ⟨b, rfl⟩ := hq
      obtain ⟨u, v, hu, hv, hbu, hiv, hd⟩ := separate_infinity b
      exact ⟨v, u, hv, hu, hiv, hbu, hd.symm⟩
    · exact (hpq rfl).elim

attribute [instance] hausdorff_space

/-- Nonvacuous compact Hausdorff instance: the added point is distinct from
all points in the first affine image, and its separation uses actual opens. -/
theorem topology_model :
    CompactSpace Space ∧ T2Space Space ∧ infinity ∉ Set.range (inclusion false) ∧
      ∃ u v : Set Space, IsOpen u ∧ IsOpen v ∧
        inclusion false ⟨(0, 0), by norm_num [InfinityChart.curve]⟩ ∈ u ∧ infinity ∈ v ∧ Disjoint u v := by
  exact ⟨compact_space, hausdorff_space, infinity_not_first, separate_infinity _⟩

end Bolza.CurveTopology
