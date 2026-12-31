/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientSegment
public import Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientOpen
public import Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientCrossing

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientSegmentArc

open PaperSkeleton.Model Hyperelliptic HyperellipticQuotientBasic HyperellipticQuotientMetric
open HyperellipticQuotientOpen HyperellipticQuotientSegment HyperellipticQuotientCrossing
open scoped ENNReal

variable {X : GenusTwo}

/-- A native minimizing segment ending at a fixed point projects with
the same distance on every subsegment. -/
theorem project_segment_distance (h : Hyperelliptic X) {a b : X.val.carrier}
    (S : MinimizingSegment X.val a b) (hb : b ∈ fixedPoints h) :
    letI := intrinsicFiniteMetric X.val
    ∀ s t : unitInterval,
      dist (project h (S.path s)) (project h (S.path t)) = dist a b * |(s : ℝ) - t| := by
  letI := intrinsicFiniteMetric X.val
  let q : unitInterval → Space h := fun t => project h (S.path t)
  have hend : dist (q 0) (q 1) = dist a b := by
    change dist (project h (S.path 0)) (project h (S.path 1)) = dist a b
    change h.ι b = b at hb
    rw [S.path.source, S.path.target, dist_project, hb, min_self]
  have hbound (s t : unitInterval) : dist (q s) (q t) ≤ dist (q 0) (q 1) * |(s : ℝ) - t| := by
    change dist (project h (S.path s)) (project h (S.path t)) ≤ _
    rw [dist_project, hend, ← S.distance s t]
    exact min_le_left _ _
  intro s t
  simpa only [hend] using dist_eq_of_endpoint_bounds q hbound s t

theorem project_injOn_segment (h : Hyperelliptic X) {a b : X.val.carrier}
    (S : MinimizingSegment X.val a b) (hab : a ≠ b) (hb : b ∈ fixedPoints h) :
    Set.InjOn (project h) (Set.range S.path) := by
  letI := intrinsicFiniteMetric X.val
  rintro _ ⟨s, rfl⟩ _ ⟨t, rfl⟩ he
  have hz : dist (project h (S.path s)) (project h (S.path t)) = 0 :=
    dist_eq_zero.mpr he
  rw [project_segment_distance h S hb s t] at hz
  have hne : dist a b ≠ 0 := fun hd => hab (dist_eq_zero.mp hd)
  have ht : (s : ℝ) = (t : ℝ) := sub_eq_zero.mp
    (abs_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hne))
  exact congrArg (fun u : unitInterval => S.path u) (Subtype.ext ht)

/-- There is no fixed point in the interior of a segment to a nearest
other fixed point. -/
theorem nearest_segment_interior_not_fixed (h : Hyperelliptic X) {a b : X.val.carrier}
    (S : MinimizingSegment X.val a b) (hab : Nearest h a b) (t : unitInterval)
    (ht₀ : 0 < (t : ℝ)) (ht₁ : (t : ℝ) < 1) :
    S.path t ∉ fixedPoints h := by
  letI := intrinsicFiniteMetric X.val
  have hpos : 0 < dist a b := dist_pos.mpr hab.2.2.1.symm
  have hnear := dist_from_start S t
  have hne : S.path t ≠ a := by
    intro he
    rw [he, dist_self] at hnear
    exact (mul_pos hpos ht₀).ne' hnear.symm
  have hlt : dist a (S.path t) < dist a b := by
    calc
      dist a (S.path t) = dist a b * (t : ℝ) := hnear
      _ < dist a b * 1 := mul_lt_mul_of_pos_left ht₁ hpos
      _ = dist a b := mul_one _
  apply not_fixed_of_lt_nearest h hab hne
  rw [← edist_intrinsicFiniteMetric X.val a (S.path t), ← edist_intrinsicFiniteMetric X.val a b,
    edist_dist, edist_dist]
  exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg dist_nonneg).mpr hlt

theorem nearest_segment_fixed_iff (h : Hyperelliptic X) {a b : X.val.carrier}
    (S : MinimizingSegment X.val a b) (hab : Nearest h a b) (t : unitInterval) :
    S.path t ∈ fixedPoints h ↔ t = 0 ∨ t = 1 := by
  constructor
  · intro ht
    by_cases hzero : t = 0
    · exact Or.inl hzero
    by_cases hone : t = 1
    · exact Or.inr hone
    have hpos : 0 < (t : ℝ) :=
      lt_of_le_of_ne t.property.1 (fun he => hzero (Subtype.ext he.symm))
    have hlt : (t : ℝ) < 1 :=
      lt_of_le_of_ne t.property.2 (fun he => hone (Subtype.ext he))
    exact (nearest_segment_interior_not_fixed h S hab t hpos hlt ht).elim
  · rintro (rfl | rfl)
    · rw [S.path.source]
      exact hab.1
    · rw [S.path.target]
      exact hab.2.1

/-- The two halves of a doubled nearest segment meet only at its fixed
endpoints. This is a trace statement before the endpoint geodesic argument. -/
theorem nearest_segment_inter_image (h : Hyperelliptic X) {a b : X.val.carrier}
    (S : MinimizingSegment X.val a b) (hab : Nearest h a b) :
    Set.range S.path ∩ h.ι '' Set.range S.path = {a, b} := by
  ext p
  constructor
  · rintro ⟨⟨s, hs⟩, q, hq, he⟩
    rw [Set.mem_insert_iff, Set.mem_singleton_iff]
    have hp : p ∈ Set.range S.path := ⟨s, hs⟩
    have hπ : project h q = project h p :=
      (project_ι h q).symm.trans (congrArg (project h) he)
    have hqp := project_injOn_segment h S hab.2.2.1.symm hab.2.1 hq hp hπ
    have hfix : S.path s ∈ fixedPoints h := by
      change h.ι (S.path s) = S.path s
      rw [hs, ← hqp]
      exact he.trans hqp.symm
    rcases (nearest_segment_fixed_iff h S hab s).1 hfix with hzero | hone
    · left
      simpa only [hzero, S.path.source] using hs.symm
    · right
      simpa only [hone, S.path.target] using hs.symm
  · intro hp
    rw [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with hpa | hpb
    · rw [hpa]
      exact ⟨⟨0, S.path.source⟩, a, ⟨0, S.path.source⟩, hab.1⟩
    · rw [hpb]
      exact ⟨⟨1, S.path.target⟩, b, ⟨1, S.path.target⟩, hab.2.1⟩

end Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientSegmentArc
