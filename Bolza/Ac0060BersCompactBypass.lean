/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.BersDraft.BoxTraceAreaDisplacement
import Bolza.PaperSkeleton.BersDraft.BoxTraceAreaIntegral
import Bolza.PaperSkeleton.BersDraft.CutTopologySideArea
import Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientArcLift
import Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientSegmentCover
import Bolza.PaperSkeleton.GenusArea
import Bolza.PaperSkeleton.MetricPants.LiftedSides
import Bolza.PaperSkeleton.ShortestMatching.Uncrossing
import Bolza.WPDiskVolume
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! The cuff length window.
The strict lower bound on the intrinsic systole is an input. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.Ac0060BersCompactBypass

open MeasureTheory Metric Set
open PaperSkeleton
open Model Geodesics
open PaperSkeleton.BersDraft
open Hyperelliptic HyperellipticQuotientBasic HyperellipticQuotientBranchArc
open HyperellipticQuotientMetric
open PaperSkeleton.ShortestMatching.Uncrossing (matchingCost exists_shortest_disjoint_matching)
open scoped BigOperators ENNReal UpperHalfPlane

/-- The volume of the projected open disk on the supplied surface, up to
and including the open half-systole radius. -/
theorem projected_disk_volume (X : Surface) (z : ℍ) {r : ℝ} (hr : 0 ≤ r)
    (hsys : 2 * r ≤ (systole X).toReal) :
    Model.volume X (X.projection '' ball z r) =
      ENNReal.ofReal (2 * Real.pi * (Real.cosh r - 1)) := by
  have hgap (g : X.group) (hg : g ≠ 1) : 2 * r ≤ dist z ((g : ℍ ≃ᵢ ℍ) z) :=
    hsys.trans (BoxTraceAreaDisplacement.systole_le_displacement X g hg z)
  have hdisk := WPDiskVolume.native_disk_lintegral X.group X.disjoint X.projection
    X.quotient X.projection_eq X.localDiffeo z (2 * r) r hgap le_rfl X.pullback
    (fun _ : X.carrier => (1 : ℝ≥0∞)) measurable_const
  simp only [mul_one, lintegral_const, one_mul, Measure.restrict_apply_univ] at hdisk
  rw [BoxTraceAreaIntegral.disk_lintegral_eq r hr] at hdisk
  rw [Model.volume, ThinPartSourceAtlasVolume.atlasVolume_eq X.group X.disjoint
    X.projection X.quotient X.projection_eq X.localDiffeo X.pullback]
  exact hdisk.symm

private theorem disk_area_gt_half :
    2 * Real.pi < 2 * Real.pi * (Real.cosh (273 / 200) - 1) := by
  have hsum : (∑ k ∈ Finset.range 3,
      (273 / 200 : ℝ) ^ (2 * k) / (Nat.factorial (2 * k) : ℝ)) ≤ Real.cosh (273 / 200) := by
    rw [Real.cosh_eq_tsum]
    exact (Real.hasSum_cosh (273 / 200 : ℝ)).summable.sum_le_tsum (Finset.range 3)
      (fun k _ => div_nonneg (pow_nonneg (by norm_num) _) (Nat.cast_nonneg _))
  have hcosh : (2 : ℝ) < Real.cosh (273 / 200) := by
    refine lt_of_lt_of_le ?_ hsum
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have h : (1 : ℝ) < Real.cosh (273 / 200) - 1 := by linarith only [hcosh]
  simpa only [mul_one] using mul_lt_mul_of_pos_left h Real.two_pi_pos

private theorem projected_disks_intersect (X : GenusTwo) (z w : ℍ)
    (hsys : (273 / 100 : ℝ) ≤ (systole X.val).toReal) :
    ((X.val.projection '' ball z (273 / 200)) ∩
      (X.val.projection '' ball w (273 / 200))).Nonempty := by
  let U := X.val.projection '' ball z (273 / 200)
  let V := X.val.projection '' ball w (273 / 200)
  change (U ∩ V).Nonempty
  by_contra hmiss
  have hdis : Disjoint U V := Set.disjoint_left.mpr fun p hp hq => hmiss ⟨p, hp, hq⟩
  have hV : IsOpen V := PaperSkeleton.MetricPants.LiftedSides.projection_open X.val _ isOpen_ball
  have hsum := measure_union (μ := Model.volume X.val) hdis hV.measurableSet
  have hle := measure_mono (μ := Model.volume X.val) (subset_univ (U ∪ V))
  rw [hsum] at hle
  have hfinite := CutTopologySideArea.native_volume_ne_top X.val
  have hreal := ENNReal.toReal_mono (hfinite univ) hle
  have hr : 2 * (273 / 200 : ℝ) ≤ (systole X.val).toReal := by linarith only [hsys]
  have hUarea := projected_disk_volume X.val z (by norm_num : (0 : ℝ) ≤ 273 / 200) hr
  have hVarea := projected_disk_volume X.val w (by norm_num : (0 : ℝ) ≤ 273 / 200) hr
  change Model.volume X.val U = _ at hUarea
  change Model.volume X.val V = _ at hVarea
  rw [ENNReal.toReal_add (hfinite U) (hfinite V), hUarea, hVarea,
    ENNReal.toReal_ofReal (le_trans Real.two_pi_pos.le disk_area_gt_half.le)] at hreal
  change _ ≤ area X.val at hreal
  have harea : area X.val = 4 * Real.pi := by
    rw [PaperSkeleton.GenusArea.area_of_genus X.val 2 X.property]
    norm_num
  rw [harea] at hreal
  linarith only [hreal, disk_area_gt_half]

/-- Every pair of points of the actual genus-two metric is at distance
strictly less than `2.73` if its intrinsic systole is at least `2.73`. -/
theorem surface_dist_lt_of_systole (X : GenusTwo)
    (hsys : (273 / 100 : ℝ) ≤ (systole X.val).toReal) (x y : X.val.carrier) :
    letI := intrinsicFiniteMetric X.val
    dist x y < 273 / 100 := by
  letI := intrinsicFiniteMetric X.val
  obtain ⟨z, rfl⟩ := projection_surjective X.val x
  obtain ⟨w, rfl⟩ := projection_surjective X.val y
  obtain ⟨p, ⟨u, hu, hup⟩, ⟨v, hv, hvp⟩⟩ := projected_disks_intersect X z w hsys
  have hz : dist (X.val.projection z) p < 273 / 200 := by
    rw [← hup, dist_comm]
    exact (HyperellipticQuotientSegmentCover.projection_dist_le X.val u z).trans_lt (mem_ball.mp hu)
  have hw : dist p (X.val.projection w) < 273 / 200 := by
    rw [← hvp]
    exact (HyperellipticQuotientSegmentCover.projection_dist_le X.val v w).trans_lt (mem_ball.mp hv)
  linarith only [dist_triangle (X.val.projection z) p (X.val.projection w), hz, hw]

/-- The length clause of `ShortestMatching.Admissible` for the cuff
of a distance-realizing slit. Its full length is twice the slit length. -/
theorem shortest_slit_length {X : GenusTwo} {h : Hyperelliptic X} {x y : X.val.carrier}
    (slit : BranchArc h (project h x) (project h y))
    (hsys : (2.73 : ℝ) < (systole X.val).toReal)
    (hshort : slit.length = dist (project h x) (project h y)) :
    2.73 < 2 * slit.length ∧ 2 * slit.length < 5.46 := by
  obtain ⟨c, _, _, _, hc⟩ := HyperellipticQuotientArcLift.lift_branchArc h slit
  have hlen := ENNReal.toReal_mono ENNReal.ofReal_ne_top (systole_le_length c)
  rw [ENNReal.toReal_ofReal c.positive.le, hc] at hlen
  have hs : (273 / 100 : ℝ) ≤ (systole X.val).toReal := calc
    (273 / 100 : ℝ) = 2.73 := by norm_num
    _ ≤ _ := hsys.le
  letI := intrinsicFiniteMetric X.val
  have hslit : slit.length < 273 / 100 := by
    rw [hshort, dist_project h x y]
    exact (min_le_left _ _).trans_lt (surface_dist_lt_of_systole X hs x y)
  refine ⟨hsys.trans_le hlen, ?_⟩
  calc
    _ < 2 * (273 / 100 : ℝ) := mul_lt_mul_of_pos_left hslit zero_lt_two
    _ = _ := by norm_num

/-- The actual shortest matching supplies the slits and the cuff window
in the same quotient, before any change of labels or marked coordinates. -/
theorem exists_shortest_matching_with_length_bounds {X : GenusTwo} (h : Hyperelliptic X)
    (hsys : (2.73 : ℝ) < (systole X.val).toReal) :
    ∃ (ends : Fin 3 × Fin 2 ≃ ↥(fixedPoints h))
      (slits : ∀ i : Fin 3, BranchArc h (project h (ends (i, 0)).val) (project h (ends (i, 1)).val)),
      (∀ other, matchingCost h ends ≤ matchingCost h other) ∧
      (∀ i, (slits i).length = dist (project h (ends (i, 0)).val) (project h (ends (i, 1)).val)) ∧
      Pairwise (fun i j => Disjoint (range (slits i).path) (range (slits j).path)) ∧
      ∀ i, 2.73 < 2 * (slits i).length ∧ 2 * (slits i).length < 5.46 := by
  obtain ⟨ends, slits, hmin, hshort, hdis⟩ := exists_shortest_disjoint_matching h
  exact ⟨ends, slits, hmin, hshort, hdis, fun i => shortest_slit_length (slits i) hsys (hshort i)⟩

end Bolza.Ac0060BersCompactBypass
