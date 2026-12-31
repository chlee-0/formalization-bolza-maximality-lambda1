/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientArcLiftMetric
public import Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientArcStraight
import Bolza.PaperSkeleton.ClosedGeodesicsLoops
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientArcDevelop

open Model Hyperelliptic HyperellipticQuotientBasic HyperellipticQuotientMetric
open HyperellipticQuotientBranchArc HyperellipticQuotientArcLiftMetric HyperellipticQuotientArcStraight
open ClosedGeodesicsLoops
open Metric Set Topology
open scoped ENNReal UpperHalfPlane

variable {X : GenusTwo}

private theorem branchArc_halfPlane_local_speed (h : Hyperelliptic X) {u v : Space h}
    (a : BranchArc h u v) {p q : X.val.carrier} (F : Path p q)
    (hF : ∀ t : unitInterval, project h (F t) = a.path t)
    (H : C(unitInterval, ℍ)) (hH : X.val.projection ∘ H = F)
    (t : unitInterval) (ht₀ : t ≠ 0) (ht₁ : t ≠ 1) :
    ∃ r > 0, ∀ s ∈ ball t r, ∀ w ∈ ball t r, dist (H s) (H w) = a.length * dist s w := by
  letI := intrinsicFiniteMetric X.val
  obtain ⟨R, hR, hd⟩ := projection_local_distance X.val (H t)
  obtain ⟨δ, hδ, hB⟩ := Metric.mem_nhds_iff.mp (H.continuous.continuousAt.preimage_mem_nhds
    (ball_mem_nhds (H t) hR))
  obtain ⟨r, hr, hl⟩ := branchArc_lift_local_speed h a F hF t ht₀ ht₁
  refine ⟨min δ r, lt_min hδ hr, fun s hs w hw => ?_⟩
  have hsub₁ : ball t (min δ r) ⊆ ball t δ := ball_subset_ball (min_le_left _ _)
  have hsub₂ : ball t (min δ r) ⊆ ball t r := ball_subset_ball (min_le_right _ _)
  have he : intrinsicEDist X.val (F s) (F w) = edist (H s) (H w) := by
    rw [← congrFun hH s, ← congrFun hH w]
    exact hd _ (hB (hsub₁ hs)) _ (hB (hsub₁ hw))
  have hdist : dist (F s) (F w) = dist (H s) (H w) := by
    change (intrinsicEDist X.val (F s) (F w)).toReal = dist (H s) (H w)
    rw [he, edist_dist, ENNReal.toReal_ofReal dist_nonneg]
  exact hdist.symm.trans (hl s (hsub₂ hs) w (hsub₂ hw))

private theorem restrict_local_speed (H : C(unitInterval, ℍ)) (ell : ℝ)
    (hH : ∀ t : unitInterval, t ≠ 0 → t ≠ 1 →
      ∃ r > 0, ∀ s ∈ ball t r, ∀ w ∈ ball t r, dist (H s) (H w) = ell * dist s w)
    (t : ℝ) (ht : t ∈ Ioo 0 1) :
    ∃ r > 0, ball t r ⊆ Ioo 0 1 ∧ ∀ s ∈ ball t r, ∀ w ∈ ball t r,
      dist (H (projIcc 0 1 zero_le_one s)) (H (projIcc 0 1 zero_le_one w)) = ell * |s - w| := by
  let tp : unitInterval := ⟨t, ht.1.le, ht.2.le⟩
  have ht₀ : tp ≠ 0 := fun he => ht.1.ne' (congrArg Subtype.val he)
  have ht₁ : tp ≠ 1 := fun he => ht.2.ne (congrArg Subtype.val he)
  obtain ⟨R, hR, hd⟩ := hH tp ht₀ ht₁
  obtain ⟨δ, hδ, hI⟩ := Metric.mem_nhds_iff.mp (isOpen_Ioo.mem_nhds ht)
  let r := min δ R
  have hsub : ball t r ⊆ Ioo 0 1 := (ball_subset_ball (min_le_left _ _)).trans hI
  have hp (s : ℝ) (hs : s ∈ ball t r) : projIcc 0 1 zero_le_one s ∈ ball tp R := by
    have hi : s ∈ Icc 0 1 := ⟨(hsub hs).1.le, (hsub hs).2.le⟩
    rw [projIcc_of_mem zero_le_one hi]
    change dist s t < R
    exact (mem_ball.mp hs).trans_le (min_le_right _ _)
  refine ⟨r, lt_min hδ hR, hsub, fun s hs w hw => ?_⟩
  have he := hd _ (hp s hs) _ (hp w hw)
  rw [projIcc_of_mem zero_le_one (show s ∈ Icc 0 1 from ⟨(hsub hs).1.le, (hsub hs).2.le⟩),
    projIcc_of_mem zero_le_one (show w ∈ Icc 0 1 from ⟨(hsub hw).1.le, (hsub hw).2.le⟩)] at he ⊢
  exact he.trans (congrArg (ell * ·) (Real.dist_eq s w))

/-- Develop the continuous lifted branch arc in the half-plane. The
line agrees with the chosen lift on the whole closed interval. -/
theorem develop_branchArc_lift (h : Hyperelliptic X) {u v : Space h} (a : BranchArc h u v)
    {p q : X.val.carrier} (F : Path p q)
    (hF : ∀ t : unitInterval, project h (F t) = a.path t) :
    ∃ G : ℝ → ℍ, Isometry G ∧ ∀ t : unitInterval,
      X.val.projection (G (a.length * (t : ℝ))) = F t := by
  obtain ⟨z, hz⟩ := projection_surjective X.val (F 0)
  obtain ⟨H, hH, _⟩ := (projection_covering X.val).exists_path_lifts F.toContinuousMap z hz.symm
  let H' : ℝ → ℍ := H ∘ projIcc 0 1 zero_le_one
  have hH' : Continuous H' := H.continuous.comp continuous_projIcc
  obtain ⟨G, hG, hg⟩ := straight_on_unitInterval a.length a.positive H' hH'
    (restrict_local_speed H a.length (branchArc_halfPlane_local_speed h a F hF H hH))
  refine ⟨G, hG, fun t => ?_⟩
  have he := hg t.val t.property
  change H (projIcc 0 1 zero_le_one t.val) = G (a.length * t.val) at he
  rw [projIcc_of_mem zero_le_one t.property] at he
  exact (congrArg X.val.projection he.symm).trans (congrFun hH t)

end Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientArcDevelop
