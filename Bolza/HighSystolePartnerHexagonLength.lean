/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.HighSystolePartnerHexagonTiles
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.HighSystolePartnerHexagonLength

open Set Filter Topology PaperSkeleton.Model PaperSkeleton.Theta
open HyperbolicPants.Gluing (Pants)
open PaperSkeleton.MetricPants.ActualCutInputs PaperSkeleton.MetricPants.ActualHexagonsClosure
open PaperSkeleton.MetricPants.CutPieceCover PaperSkeleton.MetricPants.LiftedSides
open ThetaFamily.Dumbbell.RealizeCutPants HighSystolePartnerHexagonTiles
open scoped UpperHalfPlane

private theorem distance_le_of_locally_le {Y : Type*} [MetricSpace Y]
    (f : C(unitInterval, Y)) (L : ℝ)
    (hlocal : ∀ r : unitInterval, ∀ᶠ s in 𝓝 r,
      dist (f r) (f s) ≤ L * |(r : ℝ) - (s : ℝ)|) :
    dist (f 0) (f 1) ≤ L := by
  let S : Set unitInterval := {s | dist (f 0) (f s) ≤ L * (s : ℝ)}
  have hc : IsClosed S := isClosed_le (continuous_const.dist f.continuous)
    (continuous_const.mul continuous_subtypeVal)
  have hK : IsCompact S := hc.isCompact
  have h0 : (0 : unitInterval) ∈ S := by simp [S]
  obtain ⟨r, hr, hm⟩ := hK.exists_isMaxOn ⟨0, h0⟩ continuous_subtypeVal.continuousOn
  have hmax := isMaxOn_iff.mp hm
  have h1 : r = 1 := by
    by_contra hn
    have hr1 : (r : ℝ) < 1 := lt_of_le_of_ne r.property.2 (fun h => hn (Subtype.ext h))
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (hlocal r)
    obtain ⟨s, hrs, hs⟩ := exists_between
      (lt_min hr1 (show (r : ℝ) < r.val + ε by linarith))
    let t : unitInterval := ⟨s, r.property.1.trans hrs.le, (lt_min_iff.mp hs).1.le⟩
    have ht : t ∈ Metric.ball r ε := by
      change dist s r.val < ε
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hrs.le)]
      linarith only [(lt_min_iff.mp hs).2]
    have hloc := hball ht
    change dist (f r) (f t) ≤ L * |r.val - s| at hloc
    rw [abs_of_neg (sub_neg.mpr hrs)] at hloc
    have hmem : t ∈ S := by
      change dist (f 0) (f t) ≤ L * s
      change dist (f 0) (f r) ≤ L * r.val at hr
      linarith only [dist_triangle (f 0) (f r) (f t), hr, hloc]
    exact hrs.not_ge (hmax t hmem)
  subst r
  simpa [S] using hr

/-- Compare a developed constant-speed segment in the closed cut with
the distance in its sewn pants. Locally every nearby point shares one
of the finitely many closed hexagons through the current point. -/
theorem pants_dist_le_segment {X : GenusTwo} {l : Lengths} {D : PantsDecomposition X l}
    {b : Bool} {I : CutInputs D b} (P : CutPants I)
    (F : C(unitInterval, ClosedPiece D b I.z)) (L : ℝ)
    (hF : ∀ s t : unitInterval, dist (F s).val (F t).val = L * |(s : ℝ) - (t : ℝ)|) :
    dist (toPants P (F 0)) (toPants P (F 1)) ≤ L := by
  let f : C(unitInterval, Pants P.G₀.hexagon) :=
    ⟨toPants P ∘ F, P.equiv.symm.continuous.comp
      ((cutProject_continuous X.val _).comp F.continuous)⟩
  apply distance_le_of_locally_le f L
  intro r
  have hnear := (tiles_locallyFinite P).eventually_subset (tile_closed P) (F r).val
  have hc : ContinuousAt (fun t : unitInterval => (F t).val) r :=
    (continuous_subtypeVal.comp F.continuous).continuousAt
  filter_upwards [hc.eventually hnear] with s hs
  obtain ⟨j, hj⟩ := exists_tile P (F s)
  change dist (toPants P (F r)) (toPants P (F s)) ≤ _
  exact ((tile_dist P j (F r) (F s) (hs hj) hj).trans (hF r s)).le

end Bolza.HighSystolePartnerHexagonLength
