/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.HyperellipticQuotientG9SeparatorOrientedSewnChart
public import Bolza.HyperellipticQuotientG9SeparatorTorusComparison
public import Bolza.HyperellipticQuotientG9SeparatorNeighborhood

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.HyperellipticQuotientG9SeparatorNarrowNeighborhood

open Set Bolza.PaperSkeleton.Model Bolza.PaperSkeleton.ClosedGeodesicsHomotopy
open Bolza.PeakMarkedChart.HandleQuotient (region)
open HyperellipticQuotientG9SeparatorMarkedOverlap HyperellipticQuotientG9SeparatorNeighborhood
open HyperellipticQuotientG9SeparatorProjectedBoundary HyperellipticQuotientG9SeparatorSquareWord
open HyperellipticQuotientG9SeparatorBandInterior HyperellipticQuotientG9SeparatorTorusComparison
open HyperellipticQuotientG9SeparatorOrientedSewnChart

private theorem free_commutator_of_based {X : Surface} {x y : X.carrier}
    (a b : Path x x) (p q : Path y y) (he : x = y)
    (ha : a.Homotopic (p.cast he he)) (hb : b.Homotopic (q.cast he he)) :
    FreeHomotopic X (((a.trans b).trans a.symm).trans b.symm)
      (((p.trans q).trans p.symm).trans q.symm) := by
  subst y
  simp only [Path.cast_rfl_rfl] at ha hb
  obtain ⟨H⟩ := (((ha.hcomp hb).hcomp ha.symm₂).hcomp hb.symm₂)
  exact ⟨{ toHomotopy := H.toHomotopy
           prop' := fun t => (H.target t).trans (H.source t).symm }⟩

/-- The prescribed based periods bound an embedded one-holed torus
in every open neighborhood of the crossing pair, with the actual
frontier in the free class of their commutator. -/
theorem narrowCommutatorNeighborhood (X : GenusTwo) : NarrowCommutatorNeighborhood X := by
  intro P a b U ha hb hai hbi hU hP
  obtain ⟨M⟩ := exists_marked_overlap P U hU hP
  obtain ⟨E, hE, ha', hb'⟩ := exists_oriented_sewn_chart M a b ha hb hai hbi
  obtain ⟨hc, hd, ht⟩ := region_regular M
  obtain ⟨hf, hi⟩ := projected_frontier E hc.isClosed
  let N : SpineNeighborhood P :=
    { region := region M
      compact := hc
      torus := torusModel_of_square (X := X) E
      denseInterior := hd
      contains := ht
      base := projectModel E (squareBase 0)
      boundary := projectPath E (rectangleLoop 0)
      frontier_eq := hf
      embedded := hi }
  refine ⟨N, union_subset M.first_inside M.second_inside, ?_⟩
  have hw := free_commutator_of_based (X := X.val) a b (projectPath E horizontal) (projectPath E vertical)
    hE ha' hb'
  exact ContinuousMap.HomotopicWith.trans hw
    (ContinuousMap.HomotopicWith.symm (projected_commutator E))

end Bolza.HyperellipticQuotientG9SeparatorNarrowNeighborhood
