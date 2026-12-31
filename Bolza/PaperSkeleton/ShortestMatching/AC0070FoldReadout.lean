/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.ShortestMatching.AC0070FoldReadoutCenter
import Bolza.PaperSkeleton.ShortestMatching.AC0070FoldReadoutMarking
import Bolza.PaperSkeleton.ShortestMatching.AC0070FoldReadoutScalar
import Bolza.PaperSkeleton.ShortestMatching.FirstPantLiftTransport
import Bolza.PaperSkeleton.ShortestMatching.OrderedMarkedDouble
import Bolza.PaperSkeleton.KYGlobal.SystoleBound

/-! The signed fold readout on the same physical double as the native shortest
matching. The separating test is a separate clause of `Admissible`.

The readout uses the period and sign conventions of the shortest matching
and the systole bound in `KYGlobal.SystoleBound`. With the separation
clause supplied, the finite comparison follows from
`Order22FittedTrialReplay.finiteComparison_of_gauss`. The marked transport
provides the centering step. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Bolza.PaperSkeleton.ShortestMatching.AC0070FoldReadout

open Set Model Theta
open BersDraft.Hyperelliptic BersDraft.HyperellipticQuotientBasic
open AC0070FoldReadoutCenter
open AC0070FoldReadoutMarking (Marking)
open AC0070FoldReadoutIsometry (isoEquiv)
open AC0070FoldReadoutScalar (FoldClauses foldClauses_of_developed)
open KYGlobal.ShortestMatching (level)
open MatchedPants (Slits slitLengths)
open Uncrossing (matchingCost)

private theorem marked_mirror {X : GenusTwo} {h : Hyperelliptic X}
    {ends : Fin 3 × Fin 2 ≃ ↥(fixedPoints h)} {slits : Slits h ends} {p : Point}
    (M : Marking slits (twist p)) : Nonempty (Marking slits (twist p.mirror)) := by
  have ht : twist p.mirror = fun i => -twist p i := by
    funext i
    simp only [twist, Point.mirror, mul_neg]
  rw [ht]
  exact M.mirror

private theorem exists_centered_fold_readout {X : GenusTwo} {h : Hyperelliptic X}
    {ends : Fin 3 × Fin 2 ≃ ↥(fixedPoints h)} (slits : Slits h ends) {t : Triple}
    (M : Marking slits t)
    (hmin : ∀ other, matchingCost h ends ≤ matchingCost h other)
    (hlen : ∀ i, (slits i).length = dist (project h (ends (i, 0)).val)
      (project h (ends (i, 1)).val)) :
    ∃ p : Point, p.lengths = slitLengths slits ∧
      0 ≤ p.ratios 0 ∧ (∀ i, -(1 / 2 : ℝ) ≤ p.ratios i ∧ p.ratios i ≤ 1 / 2) ∧
      FoldClauses p ∧ Nonempty (Marking slits (twist p)) := by
  let l := slitLengths slits
  obtain ⟨r, ht, hcap, hcenter⟩ := M.exists_centered
  obtain ⟨D⟩ := FirstPantLiftTransport.nonempty_of_marked_double h l t M.iso M.quotient M.square
  obtain ⟨hpairs, hcycle⟩ := DevelopedFoldCosts.bounds_of_developed_folds slits hmin
    (isoEquiv M.iso) M.quotient D M.conjugates M.square M.trace r ht hcap hlen
  let p := pointOfHalfTwists l r
  have hr : (fun i => p.lengths.val i / 2 * p.ratios i) = r :=
    funext (halfLength_mul_ratio l r)
  have hs (i : Fin 3) : (slits i).length = p.lengths.val i / 2 := by
    change (slits i).length = 2 * (slits i).length / 2
    ring
  rw [← hr] at hpairs hcycle
  simp only [hs] at hpairs hcycle
  have hfold : FoldClauses p := foldClauses_of_developed p hpairs hcycle
  have hratio := ratio_bounds l r hcap
  have hM : Nonempty (Marking slits (twist p)) := by
    change Nonempty (Marking slits (twist (pointOfHalfTwists l r)))
    rw [twist_eq_double]
    exact hcenter
  by_cases hzero : 0 ≤ p.ratios 0
  · exact ⟨p, rfl, hzero, hratio, hfold, hM⟩
  · refine ⟨p.mirror, rfl, neg_nonneg.mpr (le_of_not_ge hzero), ?_,
      AC0070FoldReadoutScalar.FoldClauses.mirror p hfold, ?_⟩
    · intro i
      change -(1 / 2 : ℝ) ≤ -p.ratios i ∧ -p.ratios i ≤ 1 / 2
      obtain ⟨hlo, hhi⟩ := hratio i
      exact ⟨by linarith, by linarith⟩
    · obtain ⟨M'⟩ := hM
      exact marked_mirror (p := p) M'

/-- At the native spectral level, the ordered shortest matching gives the pair
and cycle clauses of `Admissible` on its actual centered FN double. The length
bound is the already checked narrower `1317/250` upper cutoff. -/
theorem exists_marked_fold_window (X : GenusTwo) (hlevel : level ≤ lambda1 X.val) :
    ∃ (h : Hyperelliptic X) (ends : Fin 3 × Fin 2 ≃ ↥(fixedPoints h))
      (slits : Slits h ends) (p : Point),
      (∀ other, matchingCost h ends ≤ matchingCost h other) ∧
      (∀ i, (slits i).length = dist (project h (ends (i, 0)).val)
        (project h (ends (i, 1)).val)) ∧
      (Pairwise fun i j => Disjoint (range (slits i).path) (range (slits j).path)) ∧
      p.lengths = slitLengths slits ∧
      Monotone p.lengths.val ∧ (∀ i, 273 / 100 < p.lengths.val i ∧ p.lengths.val i < 1317 / 250) ∧
      0 ≤ p.ratios 0 ∧ (∀ i, -(1 / 2 : ℝ) ≤ p.ratios i ∧ p.ratios i ≤ 1 / 2) ∧
      FoldClauses p ∧ Nonempty (Marking slits (twist p)) := by
  obtain ⟨h, ends, slits, hmin, hlen, hdis, horder, hwindow, t, E, Q, hconj, hsquare, hc⟩ :=
    OrderedMarkedDouble.exists_ordered_marked_window X (KYGlobal.SystoleBound.systole_toReal_gt X hlevel)
  let M : Marking slits t := ⟨E, Q, hconj, hsquare, fun i => (hc i).1, fun i => (hc i).2⟩
  obtain ⟨p, hp, hzero, hratio, hfold, hmark⟩ := exists_centered_fold_readout slits M hmin hlen
  refine ⟨h, ends, slits, p, hmin, hlen, hdis, hp, ?_, ?_, hzero, hratio, hfold, hmark⟩
  · rw [hp]
    exact horder
  · rw [hp]
    exact hwindow

end Bolza.PaperSkeleton.ShortestMatching.AC0070FoldReadout
