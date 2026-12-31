/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientBranchArc
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientG4ConstructContact

open Model Hyperelliptic HyperellipticQuotientBasic HyperellipticQuotientBranchArc
open Metric Set

variable {X : GenusTwo} {h : Hyperelliptic X}

private theorem interval_symm_dist (t s : unitInterval) :
    dist (unitInterval.symm t) (unitInterval.symm s) = dist t s := by
  change dist (1 - (t : ℝ)) (1 - (s : ℝ)) = dist (t : ℝ) (s : ℝ)
  rw [Real.dist_eq, Real.dist_eq,
    show 1 - (t : ℝ) - (1 - (s : ℝ)) = -((t : ℝ) - (s : ℝ)) by ring, abs_neg]

/-- Read an actual branch edge in the reverse direction with its original
trace and speed. The opposite orientation stored in a graph can have a
different trace. -/
def reverseBranchArc {u v : Space h} (a : BranchArc h u v) : BranchArc h v u where
  path := a.path.symm
  length := a.length
  positive := a.positive
  injective := a.injective.comp unitInterval.symm_involutive.injective
  branch_iff := by
    intro t
    change a.path (unitInterval.symm t) ∈ project h '' fixedPoints h ↔ _
    rw [a.branch_iff]
    constructor
    · rintro (ht | ht)
      · exact Or.inr (unitInterval.symm_involutive.injective (ht.trans unitInterval.symm_one.symm))
      · exact Or.inl (unitInterval.symm_involutive.injective (ht.trans unitInterval.symm_zero.symm))
    · rintro (rfl | rfl)
      · exact Or.inr unitInterval.symm_zero
      · exact Or.inl unitInterval.symm_one
  local_distance := by
    intro t
    obtain ⟨r, hr, hlocal⟩ := a.local_distance (unitInterval.symm t)
    have hin {s : unitInterval} (hs : s ∈ ball t r) :
        unitInterval.symm s ∈ ball (unitInterval.symm t) r := by
      simpa only [mem_ball, interval_symm_dist] using hs
    refine ⟨r, hr, fun s hs w hw => ?_⟩
    change dist (a.path (unitInterval.symm s)) (a.path (unitInterval.symm w)) = _
    exact (hlocal _ (hin hs) _ (hin hw)).trans (congrArg (a.length * ·) (interval_symm_dist s w))

theorem reverseBranchArc_range {u v : Space h} (a : BranchArc h u v) :
    range (reverseBranchArc a).path = range a.path := Path.symm_range a.path

/-- A closed obstacle first met in the interior has a least contact
parameter, and the proper prefix is disjoint from that obstacle. -/
theorem exists_first_contact {Y : Type*} [TopologicalSpace Y] {u v : Y}
    (p : Path u v) {K : Set Y} (hK : IsClosed K) (hstart : u ∉ K)
    {s : unitInterval} (hs : (s : ℝ) < 1) (hcontact : p s ∈ K) :
    ∃ t : unitInterval, 0 < (t : ℝ) ∧ (t : ℝ) < 1 ∧ (t : ℝ) ≤ (s : ℝ) ∧ p t ∈ K ∧
      ∀ z : unitInterval, (z : ℝ) < (t : ℝ) → p z ∉ K := by
  have hclosed : IsClosed (p ⁻¹' K) := hK.preimage p.continuous
  obtain ⟨t, ht, hmin⟩ := hclosed.isCompact.exists_isMinOn
    (show (p ⁻¹' K).Nonempty from ⟨s, hcontact⟩) continuous_subtypeVal.continuousOn
  have ht₀ : 0 < (t : ℝ) := by
    apply lt_of_le_of_ne t.property.1
    intro hzero
    have he : t = 0 := Subtype.ext hzero.symm
    change p t ∈ K at ht
    exact hstart (by simpa only [he, p.source] using ht)
  have hts : (t : ℝ) ≤ (s : ℝ) := hmin hcontact
  exact ⟨t, ht₀, hts.trans_lt hs, hts, ht, fun z hz hzin => (not_lt_of_ge (hmin hzin)) hz⟩

/-- A contact in the first half of a developed branch arc leaves at most
half its length in the initial leg of the replacement. -/
theorem first_half_distance {Y : Type*} [MetricSpace Y]
    (G : ℝ → Y) (hG : Isometry G) {a : ℝ} (ha : 0 ≤ a)
    {t : unitInterval} (ht : (t : ℝ) ≤ 1 / 2) :
    dist (G 0) (G (a * (t : ℝ))) ≤ a / 2 := by
  rw [hG.dist_eq, Real.dist_eq, zero_sub, abs_neg,
    abs_of_nonneg (mul_nonneg ha t.property.1)]
  simpa only [mul_one_div] using mul_le_mul_of_nonneg_left ht ha

end Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientG4ConstructContact
