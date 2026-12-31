/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.HyperellipticQuotientG9SeparatorStraightening
import Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientG4ConstructTorusCuffs
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.HyperellipticQuotientG9SeparatorCrossingPair

open Set Bolza.PaperSkeleton.Model Bolza.PaperSkeleton.Geodesics
open Bolza.PaperSkeleton.ClosedGeodesicsHomotopy
open Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientG4ConstructTorusCuffs
open HyperellipticQuotientG9SeparatorStraightening

variable {X : GenusTwo}

/-- The pair obtained by doubling the two noncentral spokes at one
center, or by doubling one of the two paths in G9. -/
structure CrossingPair (X : GenusTwo) where
  first : SimpleGeodesic X.val
  second : SimpleGeodesic X.val
  center : X.val.carrier
  meeting : range first.path ∩ range second.path = {center}

def CrossingPair.trace (P : CrossingPair X) : Set X.val.carrier :=
  range P.first.path ∪ range P.second.path

theorem CrossingPair.center_mem (P : CrossingPair X) :
    P.center ∈ range P.first.path ∩ range P.second.path :=
  P.meeting.symm ▸ mem_singleton _

theorem CrossingPair.isCompact_trace (P : CrossingPair X) : IsCompact P.trace :=
  (isCompact_range P.first.path.continuous).union (isCompact_range P.second.path.continuous)

theorem CrossingPair.traces_ne (P : CrossingPair X) :
    range P.first.path ≠ range P.second.path := by
  intro he
  have hone := P.meeting
  rw [← he, inter_self] at hone
  let mid : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  have hmem (t : unitInterval) : P.first.path t = P.center :=
    mem_singleton_iff.mp (hone ▸ mem_range_self t)
  have h0 : (0 : unitInterval) ∈ {t : unitInterval | (t : ℝ) < 1} := by
    change (0 : ℝ) < 1
    exact zero_lt_one
  have hm : mid ∈ {t : unitInterval | (t : ℝ) < 1} := by
    change (1 / 2 : ℝ) < 1
    norm_num
  have h := P.first.simple h0 hm ((hmem 0).trans (hmem mid).symm)
  have hv : (0 : ℝ) = 1 / 2 := congrArg Subtype.val h
  norm_num at hv

/-- If the class has a representative missing the pair, its simple
straightening misses both curves. A coincidence with one would force
an intersection with the other. -/
theorem CrossingPair.disjoint_of_avoiding_loop (P : CrossingPair X)
    (ξ : SimpleGeodesic X.val) {x : X.val.carrier} (p : Path x x)
    (hp : FreeHomotopic X.val ξ.path p) (hd : Disjoint (range p) P.trace) :
    Disjoint (range ξ.path) P.trace := by
  have hh := disjoint_union_right.mp hd
  have avoid_first (hne : range ξ.path ≠ range P.first.path) :=
    disjoint_of_avoiding_representative ξ P.first p hp hh.1 hne
  have avoid_second (hne : range ξ.path ≠ range P.second.path) :=
    disjoint_of_avoiding_representative ξ P.second p hp hh.2 hne
  have hfirst : range ξ.path ≠ range P.first.path := by
    intro he
    exact disjoint_left.mp (avoid_second (fun h => P.traces_ne (he.symm.trans h)))
      (he.symm ▸ P.center_mem.1) P.center_mem.2
  have hsecond : range ξ.path ≠ range P.second.path := by
    intro he
    exact disjoint_left.mp (avoid_first (fun h => P.traces_ne (h.symm.trans he)))
      (he.symm ▸ P.center_mem.2) P.center_mem.1
  exact disjoint_union_right.mpr ⟨avoid_first hfirst, avoid_second hsecond⟩

theorem CrossingPair.subset_component (P : CrossingPair X)
    (ξ : SimpleGeodesic X.val) (hd : Disjoint (range ξ.path) P.trace) :
    P.trace ⊆ connectedComponentIn (range ξ.path)ᶜ P.center :=
  lifted_pair_in_component P.first P.second ξ P.center_mem
    (disjoint_union_right.mp hd).1.symm (disjoint_union_right.mp hd).2.symm

end Bolza.HyperellipticQuotientG9SeparatorCrossingPair
