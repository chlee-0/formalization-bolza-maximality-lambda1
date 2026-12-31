/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.Ac0060BersCompactBypass
import Bolza.PaperSkeleton.ShortestMatching.ShortestMarkedDouble
import Bolza.ThetaFamily.Symmetry.IntegerTwists
import Bolza.ThetaFamily.Symmetry.SurfaceSymmetries
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Fin.Tuple.Sort

/-!
This is a compact outer region for the actual shortest-matching doubles.
Twice the disk radius must lie below the systole, and the disk
must have more than half the area. The radius `1317/1000` still satisfies
both. The lower cuff bound stays `273/100`. The normalization uses the
actual slit double and its symmetries.

At length mesh `13/100` from `273/100`, the old window uses 21 intervals
per cuff. The new window uses 20. The ordered length index triples count
with repetition, giving `binom(23,3) = 1771` and `binom(22,3) = 1540`.
Splitting the last two twist signs gives four choices, or 6160 coarse
boxes with full absolute twist intervals `[0,1/2]` for the new window.
Using `11/2` with the same lower endpoint would use 22 length intervals
and 2024 ordered triples before the cut and matching tests.
These counts precede every cut or matching test. The 16 retained source
length blocks already lie below `351/100`, so this cap
alone saves none of their 64 roots or 5360 recorded visits.

The twist coordinates have a common period and admit simultaneous reversal.
The comparison using Gendulphe takes the lower systole `31/20`.
The disk argument requires the stronger systole bound `1317/500`.
The first spectral input for the KY branch is its any-cut systole
implication at `383818/100000`. The six-point involution comes from
the pants construction. The separating cut slab and the two alternative
matching tests are additional restrictions in the KY finite comparison.
-/

noncomputable section
set_option autoImplicit false

namespace Bolza.Ac0066BersCompactAlternative

open MeasureTheory Metric Set
open PaperSkeleton.Model PaperSkeleton.Geodesics PaperSkeleton.Theta
open PaperSkeleton.BersDraft
open Hyperelliptic HyperellipticQuotientBasic HyperellipticQuotientBranchArc
open HyperellipticQuotientMetric
open PaperSkeleton.ShortestMatching.MatchedPants (slitLengths)
open PaperSkeleton.ShortestMatching.ShortestMarkedDouble (exists_shortest_marked_double)
open ThetaFamily.Symmetry.ClosedDoubleFamily (closedDoubleFamily)
open ThetaFamily.Symmetry.IntegerTwists (closedDouble_integer_twist)
open ThetaFamily.Symmetry.SurfaceSymmetries (closedDouble_signed_permutation)
open scoped BigOperators ENNReal UpperHalfPlane

private theorem small_disk_area_gt_half :
    2 * Real.pi < 2 * Real.pi * (Real.cosh (1317 / 1000) - 1) := by
  have hsum : (∑ k ∈ Finset.range 5,
      (1317 / 1000 : ℝ) ^ (2 * k) / (Nat.factorial (2 * k) : ℝ)) ≤
      Real.cosh (1317 / 1000) := by
    rw [Real.cosh_eq_tsum]
    exact (Real.hasSum_cosh (1317 / 1000 : ℝ)).summable.sum_le_tsum (Finset.range 5)
      (fun k _ => div_nonneg (pow_nonneg (by norm_num) _) (Nat.cast_nonneg _))
  have hc : (2 : ℝ) < Real.cosh (1317 / 1000) := by
    refine lt_of_lt_of_le ?_ hsum
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have h : (1 : ℝ) < Real.cosh (1317 / 1000) - 1 := by linarith only [hc]
  simpa only [mul_one] using mul_lt_mul_of_pos_left h Real.two_pi_pos

private theorem projected_small_disks_intersect (X : GenusTwo) (z w : ℍ)
    (hsys : (1317 / 500 : ℝ) ≤ (systole X.val).toReal) :
    ((X.val.projection '' ball z (1317 / 1000)) ∩
      (X.val.projection '' ball w (1317 / 1000))).Nonempty := by
  let U := X.val.projection '' ball z (1317 / 1000)
  let V := X.val.projection '' ball w (1317 / 1000)
  change (U ∩ V).Nonempty
  by_contra hmiss
  have hdis : Disjoint U V := Set.disjoint_left.mpr fun p hp hq => hmiss ⟨p, hp, hq⟩
  have hVopen : IsOpen V := PaperSkeleton.MetricPants.LiftedSides.projection_open X.val _ isOpen_ball
  have hsum := measure_union (μ := PaperSkeleton.Model.volume X.val) hdis hVopen.measurableSet
  have hle := measure_mono (μ := PaperSkeleton.Model.volume X.val) (subset_univ (U ∪ V))
  rw [hsum] at hle
  have hfinite := CutTopologySideArea.native_volume_ne_top X.val
  have hreal := ENNReal.toReal_mono (hfinite univ) hle
  have hr : 2 * (1317 / 1000 : ℝ) ≤ (systole X.val).toReal := by linarith only [hsys]
  have hU := Ac0060BersCompactBypass.projected_disk_volume X.val z
    (by norm_num : (0 : ℝ) ≤ 1317 / 1000) hr
  have hV := Ac0060BersCompactBypass.projected_disk_volume X.val w
    (by norm_num : (0 : ℝ) ≤ 1317 / 1000) hr
  change PaperSkeleton.Model.volume X.val U = _ at hU
  change PaperSkeleton.Model.volume X.val V = _ at hV
  rw [ENNReal.toReal_add (hfinite U) (hfinite V), hU, hV,
    ENNReal.toReal_ofReal (Real.two_pi_pos.le.trans small_disk_area_gt_half.le)] at hreal
  change _ ≤ area X.val at hreal
  have harea : area X.val = 4 * Real.pi := by
    rw [PaperSkeleton.GenusArea.area_of_genus X.val 2 X.property]
    norm_num
  rw [harea] at hreal
  linarith only [hreal, small_disk_area_gt_half]

/-- Every intrinsic point distance is below `1317/500` as soon as that
length is at most the intrinsic systole. -/
theorem surface_dist_lt (X : GenusTwo)
    (hsys : (1317 / 500 : ℝ) ≤ (systole X.val).toReal) (x y : X.val.carrier) :
    letI := intrinsicFiniteMetric X.val
    dist x y < 1317 / 500 := by
  letI := intrinsicFiniteMetric X.val
  obtain ⟨z, rfl⟩ := projection_surjective X.val x
  obtain ⟨w, rfl⟩ := projection_surjective X.val y
  obtain ⟨p, ⟨u, hu, hup⟩, ⟨v, hv, hvp⟩⟩ := projected_small_disks_intersect X z w hsys
  have hz : dist (X.val.projection z) p < 1317 / 1000 := by
    rw [← hup, dist_comm]
    exact (HyperellipticQuotientSegmentCover.projection_dist_le X.val u z).trans_lt (mem_ball.mp hu)
  have hw : dist p (X.val.projection w) < 1317 / 1000 := by
    rw [← hvp]
    exact (HyperellipticQuotientSegmentCover.projection_dist_le X.val v w).trans_lt (mem_ball.mp hv)
  linarith only [dist_triangle (X.val.projection z) p (X.val.projection w), hz, hw]

/-- A distance-realizing slit has a doubled length in the tightened window. -/
theorem shortest_slit_length {X : GenusTwo} {h : Hyperelliptic X} {x y : X.val.carrier}
    (slit : BranchArc h (project h x) (project h y))
    (hsys : (273 / 100 : ℝ) < (systole X.val).toReal)
    (hshort : slit.length = dist (project h x) (project h y)) :
    273 / 100 < 2 * slit.length ∧ 2 * slit.length < 1317 / 250 := by
  obtain ⟨c, _, _, _, hc⟩ := HyperellipticQuotientArcLift.lift_branchArc h slit
  have hlen := ENNReal.toReal_mono ENNReal.ofReal_ne_top (systole_le_length c)
  rw [ENNReal.toReal_ofReal c.positive.le, hc] at hlen
  letI := intrinsicFiniteMetric X.val
  have hs : (1317 / 500 : ℝ) ≤ (systole X.val).toReal := by linarith only [hsys]
  have hslit : slit.length < 1317 / 500 := by
    rw [hshort, dist_project h x y]
    exact (min_le_left _ _).trans_lt (surface_dist_lt X hs x y)
  exact ⟨hsys.trans_le hlen, by linarith only [hslit]⟩

private theorem normalize_closedDouble (l : Lengths) (t : Triple)
    (hl : ∀ i, 273 / 100 < l.val i ∧ l.val i < 1317 / 250) :
    ∃ p : Point, Monotone p.lengths.val ∧
      (∀ i, 273 / 100 < p.lengths.val i ∧ p.lengths.val i < 1317 / 250) ∧
      0 ≤ p.ratios 0 ∧ (∀ i, |p.ratios i| ≤ 1 / 2) ∧
      Isometric (closedDoubleFamily l t).val (closedDoubleFamily p.lengths (twist p)).val := by
  let n (i : Fin 3) : ℤ := ⌊t i / l.val i + 1 / 2⌋
  let t' (i : Fin 3) := t i - (n i : ℝ) * l.val i
  have centered (i : Fin 3) : |t' i / l.val i| ≤ 1 / 2 := by
    apply abs_le.mpr
    change -(1 / 2 : ℝ) ≤ (t i - (n i : ℝ) * l.val i) / l.val i ∧
      (t i - (n i : ℝ) * l.val i) / l.val i ≤ 1 / 2
    rw [sub_div, mul_div_cancel_right₀ _ (l.property i).ne']
    have hlo : (n i : ℝ) ≤ t i / l.val i + 1 / 2 := Int.floor_le _
    have hhi : t i / l.val i + 1 / 2 < (n i : ℝ) + 1 := Int.lt_floor_add_one _
    constructor <;> linarith only [hlo, hhi]
  let σ := Tuple.sort l.val
  obtain ⟨s, hsign, hzero⟩ : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
      0 ≤ s * (t' (σ 0) / l.val (σ 0)) := by
    by_cases hz : 0 ≤ t' (σ 0) / l.val (σ 0)
    · exact ⟨1, Or.inl rfl, by simpa only [one_mul] using hz⟩
    · exact ⟨-1, Or.inr rfl, by simpa only [neg_one_mul, neg_nonneg] using le_of_not_ge hz⟩
  let p : Point := ⟨permute l σ, fun i => s * (t' (σ i) / l.val (σ i))⟩
  have ht : twist p = fun i => s * t' (σ i) := by
    funext i
    change l.val (σ i) * (s * (t' (σ i) / l.val (σ i))) = s * t' (σ i)
    rw [mul_left_comm, mul_div_cancel₀ _ (l.property (σ i)).ne']
  refine ⟨p, Tuple.monotone_sort l.val, fun i => hl (σ i), hzero, ?_, ?_⟩
  · intro i
    change |s * (t' (σ i) / l.val (σ i))| ≤ 1 / 2
    rcases hsign with rfl | rfl
    · simpa only [one_mul] using centered (σ i)
    · simpa only [neg_one_mul, abs_neg] using centered (σ i)
  · have he := closedDouble_signed_permutation l t' σ s hsign
    change Isometric (closedDoubleFamily l t).val (closedDoubleFamily (permute l σ) (twist p)).val
    rw [ht]
    exact (closedDouble_integer_twist l t n).trans he

/-- The shortest matching on the actual quotient puts its double in the
ordered cuff window with centered twists and nonnegative first ratio. -/
theorem exists_small_closedDouble {X : GenusTwo}
    (hsys : (273 / 100 : ℝ) < (systole X.val).toReal) :
    ∃ p : Point, Monotone p.lengths.val ∧
      (∀ i, 273 / 100 < p.lengths.val i ∧ p.lengths.val i < 1317 / 250) ∧
      0 ≤ p.ratios 0 ∧ (∀ i, |p.ratios i| ≤ 1 / 2) ∧
      Isometric X.val (closedDoubleFamily p.lengths (twist p)).val := by
  obtain ⟨_, _, slits, _, hshort, _, t, E, _, _⟩ := exists_shortest_marked_double X
  have hl : ∀ i, 273 / 100 < (slitLengths slits).val i ∧ (slitLengths slits).val i < 1317 / 250 :=
    fun i => shortest_slit_length (slits i) hsys (hshort i)
  obtain ⟨p, horder, hwindow, hsign, htwist, hp⟩ := normalize_closedDouble (slitLengths slits) t hl
  have hE : Isometric X.val (closedDoubleFamily (slitLengths slits) t).val := ⟨E⟩
  exact ⟨p, horder, hwindow, hsign, htwist, hE.trans hp⟩

end Bolza.Ac0066BersCompactAlternative

#print axioms Bolza.Ac0066BersCompactAlternative.exists_small_closedDouble
