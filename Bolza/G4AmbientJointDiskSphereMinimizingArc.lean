/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientBranchArc
public import Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientSegmentArc
import Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientCenterLift
import Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientBranchContinuation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.G4AmbientJointDiskSphereMinimizingArc

open Set Metric PaperSkeleton.Model
open PaperSkeleton.BersDraft.Hyperelliptic
open PaperSkeleton.BersDraft.HyperellipticQuotientBasic
open PaperSkeleton.BersDraft.HyperellipticQuotientMetric
open PaperSkeleton.BersDraft.HyperellipticQuotientOpen
open PaperSkeleton.BersDraft.HyperellipticQuotientBranchArc
open PaperSkeleton.BersDraft.HyperellipticQuotientBranchChart
open PaperSkeleton.BersDraft.HyperellipticQuotientBranchContinuation
open PaperSkeleton.BersDraft.HyperellipticQuotientCenterLift
open PaperSkeleton.BersDraft.HyperellipticQuotientSegment
open PaperSkeleton.BersDraft.HyperellipticQuotientSegmentArc
open scoped UpperHalfPlane

variable {X : GenusTwo}

/-- The projection is injective on the parameter of a nonconstant
minimizing segment ending at a fixed point. -/
theorem minimizing_projected_injective (h : Hyperelliptic X) {a b : X.val.carrier}
    (S : MinimizingSegment X.val a b) (hab : a ≠ b) (hb : b ∈ fixedPoints h) :
    Function.Injective (project h ∘ S.path) := by
  letI := intrinsicFiniteMetric X.val
  intro s t he
  have hz : dist (project h (S.path s)) (project h (S.path t)) = 0 := dist_eq_zero.mpr he
  rw [project_segment_distance h S hb s t] at hz
  apply Subtype.ext
  exact sub_eq_zero.mp (abs_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (dist_ne_zero.mpr hab)))

/-- A distance-realizing segment between distinct fixed points has no
interior fixed point. The half-turn at such a point would fold the
projected segment, whose parameter is injective. -/
theorem minimizing_fixed_iff (h : Hyperelliptic X) {a b : X.val.carrier}
    (S : MinimizingSegment X.val a b) (hab : a ≠ b)
    (ha : a ∈ fixedPoints h) (hb : b ∈ fixedPoints h) (t : unitInterval) :
    S.path t ∈ fixedPoints h ↔ t = 0 ∨ t = 1 := by
  constructor
  · intro ht
    by_cases h0 : t = 0
    · exact Or.inl h0
    by_cases h1 : t = 1
    · exact Or.inr h1
    exfalso
    letI := intrinsicFiniteMetric X.val
    have hpos : 0 < (t : ℝ) := lt_of_le_of_ne t.property.1
      (fun he => h0 (Subtype.ext he.symm))
    have hlt : (t : ℝ) < 1 := lt_of_le_of_ne t.property.2 (fun he => h1 (Subtype.ext he))
    let ε : ℝ := min (t : ℝ) (1 - (t : ℝ)) / 2
    have hε : 0 < ε := half_pos (lt_min hpos (sub_pos.mpr hlt))
    have hε₀ : ε ≤ (t : ℝ) := by
      have h := min_le_left (t : ℝ) (1 - (t : ℝ))
      dsimp [ε]
      linarith
    have hε₁ : ε ≤ 1 - (t : ℝ) := by
      have h := min_le_right (t : ℝ) (1 - (t : ℝ))
      dsimp [ε]
      linarith
    let s : unitInterval := ⟨(t : ℝ) - ε, by constructor <;> linarith⟩
    let u : unitInterval := ⟨(t : ℝ) + ε, by constructor <;> linarith⟩
    obtain ⟨z, hz⟩ := projection_surjective X.val (S.path t)
    obtain ⟨B⟩ := exists_branch_chart h z (by rw [hz]; exact ht)
    obtain ⟨G, hG, hG₀, htrace⟩ := exists_centered_segment_line S hab t z hz
    have hturn : B.turn (G (dist a b * ((s : ℝ) - t))) = G (dist a b * ((u : ℝ) - t)) := by
      rw [turn_line_reverse B G hG hG₀]
      congr 1
      change -(dist a b * ((t : ℝ) - ε - t)) = dist a b * ((t : ℝ) + ε - t)
      ring
    have he : (project h ∘ S.path) s = (project h ∘ S.path) u := by
      change project h (S.path s) = project h (S.path u)
      rw [htrace s, htrace u, ← hturn, B.projects_turn, project_ι]
    have hsu := congrArg Subtype.val (minimizing_projected_injective h S hab hb he)
    change (t : ℝ) - ε = (t : ℝ) + ε at hsu
    linarith only [hsu, hε]
  · rintro (rfl | rfl)
    · rw [S.path.source]
      exact ha
    · rw [S.path.target]
      exact hb

/-- Project a minimizing segment for any pair of distinct branch
representatives to an embedded geodesic branch arc. -/
def minimizingBranchArc (h : Hyperelliptic X) {a b : X.val.carrier}
    (S : MinimizingSegment X.val a b) (hab : a ≠ b)
    (ha : a ∈ fixedPoints h) (hb : b ∈ fixedPoints h) : BranchArc h (project h a) (project h b) := by
  letI := intrinsicFiniteMetric X.val
  refine ⟨S.path.map (project_continuous h), dist a b, dist_pos.mpr hab,
    minimizing_projected_injective h S hab hb, ?_, ?_⟩
  · intro t
    change project h (S.path t) ∈ project h '' fixedPoints h ↔ _
    rw [project_mem_branch_values, minimizing_fixed_iff h S hab ha hb]
  · intro t
    refine ⟨1, zero_lt_one, fun s _ u _ => ?_⟩
    change dist (project h (S.path s)) (project h (S.path u)) =
      dist a b * dist (s : ℝ) (u : ℝ)
    rw [Real.dist_eq]
    exact project_segment_distance h S hb s u

/-- The constructed branch arc carries the full projected segment trace. -/
theorem minimizingBranchArc_range (h : Hyperelliptic X) {a b : X.val.carrier}
    (S : MinimizingSegment X.val a b) (hab : a ≠ b)
    (ha : a ∈ fixedPoints h) (hb : b ∈ fixedPoints h) :
    range (minimizingBranchArc h S hab ha hb).path = project h '' range S.path := by
  change range (project h ∘ S.path) = project h '' range S.path
  exact range_comp (project h) (S.path : unitInterval → X.val.carrier)

end Bolza.G4AmbientJointDiskSphereMinimizingArc
