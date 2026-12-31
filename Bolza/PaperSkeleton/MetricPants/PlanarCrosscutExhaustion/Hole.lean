/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.MetricPants.PlanarCrosscutExhaustion.Domain
import Mathlib.Tactic.Tauto

@[expose] public section

set_option autoImplicit false

namespace Bolza.PaperSkeleton.MetricPants.PlanarCrosscutExhaustion.Hole

open Set TauCeti Bornology
open Domain

private theorem replace_frontier {U : Set ℂ} {x y : ℂ} {A B R : Path x y}
    (hcov : range A ∪ range R = frontier U)
    (hint : range A ∩ range R = {x, y}) :
    (frontier U \ (range A \ {x, y})) ∪ range B = range B ∪ range R := by
  classical
  rw [← hcov]
  ext p
  have hfoot : p ∈ ({x, y} : Set ℂ) → p ∈ range B := by
    rintro (rfl | rfl)
    · exact B.source_mem_range
    · exact B.target_mem_range
  have hboth : p ∈ range A → p ∈ range R → p ∈ ({x, y} : Set ℂ) :=
    fun ha hr => hint ▸ ⟨ha, hr⟩
  simp only [mem_union, mem_sdiff]
  tauto

private theorem retained_eq_sdiff {U : Set ℂ} {x y : ℂ} {A B R : Path x y}
    (hU : IsOpen U) (hA : range A ⊆ frontier U)
    (hd : Disjoint (inside (range B ∪ range A)) (inside (range B ∪ range R)))
    (hu : inside (range B ∪ range A) ∪ inside (range B ∪ range R) = U \ range B) :
    inside (range B ∪ range R) = U \ filledHull (range B ∪ range A) := by
  classical
  ext p
  constructor
  · intro hp
    have hslit : p ∈ U \ range B := hu ▸ Or.inr hp
    refine ⟨hslit.1, fun hf => ?_⟩
    have hpa : p ∉ range A := fun ha =>
      (disjoint_frontier_iff_isOpen.mpr hU).notMem_of_mem_left (hA ha) hslit.1
    exact Set.disjoint_left.mp hd ⟨hf, fun h => h.elim hslit.2 hpa⟩ hp
  · intro hp
    have hslit : p ∈ U \ range B := ⟨hp.1, fun hb => hp.2 (subset_filledHull (Or.inl hb))⟩
    exact (hu.symm ▸ hslit : p ∈ inside (range B ∪ range A) ∪ inside (range B ∪ range R)).resolve_left
      (fun hh => hp.2 hh.1)

private theorem finish_side {U : Set ℂ} {x y z : ℂ} {A B P Q : Path x y}
    (hU : IsOpen U) (hb : IsBounded U) (hJ : IsJordanCurve (frontier U))
    (hB : B.IsCrosscut U) (hA : range A ⊆ frontier U)
    (hC : IsJordanCurve (range B ∪ range A))
    (hcomp : connectedComponentIn (U \ range B) z = inside (range B ∪ range A))
    (hPi : Function.Injective P) (hQi : Function.Injective Q)
    (hpq : range P ∪ range Q = frontier U) (hpqi : range P ∩ range Q = {x, y})
    (hJP : IsJordanCurve (range B ∪ range P)) (hJQ : IsJordanCurve (range B ∪ range Q))
    (hd : Disjoint (inside (range B ∪ range P)) (inside (range B ∪ range Q)))
    (hu : inside (range B ∪ range P) ∪ inside (range B ∪ range Q) = U \ range B)
    (hzP : z ∈ inside (range B ∪ range P)) :
    Function.Injective Q ∧ range A ∪ range Q = frontier U ∧ range A ∩ range Q = {x, y} ∧
    IsJordanCurve (range B ∪ range Q) ∧
    frontier (U \ filledHull (range B ∪ range A)) =
      (frontier U \ (range A \ {x, y})) ∪ range B ∧
    inside (range B ∪ range Q) = U \ filledHull (range B ∪ range A) ∧
    Disjoint (inside (range B ∪ range A)) (inside (range B ∪ range Q)) ∧
    inside (range B ∪ range A) ∪ inside (range B ∪ range Q) = U \ range B := by
  have hPf : range P ⊆ frontier U := hpq ▸ subset_union_left
  have hc : inside (range B ∪ range A) = inside (range B ∪ range P) := hcomp.symm.trans
    (hB.connectedComponentIn_eq_filledHull_sdiff hU hb hJ hPi hPf hzP)
  have hcl : filledHull (range B ∪ range A) = filledHull (range B ∪ range P) :=
    hC.closure_filledHull_sdiff.symm.trans
      ((congrArg closure hc).trans hJP.closure_filledHull_sdiff)
  have hr : range A = range P := by
    rw [← hB.filledHull_range_union_range_inter_frontier hU hb hJ hA,
      ← hB.filledHull_range_union_range_inter_frontier hU hb hJ hPf, hcl]
  have hc' : range A ∪ range Q = frontier U := by rwa [hr]
  have hi' : range A ∩ range Q = {x, y} := by rwa [hr]
  rw [← hc] at hd hu
  have he := retained_eq_sdiff hU hA hd hu
  have hfront : frontier (inside (range B ∪ range Q)) = range B ∪ range Q :=
    hJQ.frontier_filledHull_sdiff
  refine ⟨hQi, hc', hi', hJQ, ?_, he, hd, hu⟩
  rw [← he, hfront, replace_frontier (B := B) hc' hi']

/-- Excise a Jordan hole with one arc on the old frontier. The other arc cuts
off the hole. The retained component has the complementary old frontier path
and the new arc as its frontier. The endpoints remain in the replacement. -/
theorem excise_hole {U : Set ℂ} {x y : ℂ} (A B : Path x y)
    (hU : IsOpen U) (hb : IsBounded U) (hJ : IsJordanCurve (frontier U))
    (hAi : Function.Injective A) (hA : range A ⊆ frontier U) (hB : B.IsCrosscut U)
    (hH : inside (range B ∪ range A) ⊆ U) :
    ∃ R : Path x y, Function.Injective R ∧
      range A ∪ range R = frontier U ∧ range A ∩ range R = {x, y} ∧
      IsJordanCurve (range B ∪ range R) ∧
      frontier (U \ filledHull (range B ∪ range A)) =
        (frontier U \ (range A \ {x, y})) ∪ range B ∧
      inside (range B ∪ range R) = U \ filledHull (range B ∪ range A) ∧
      Disjoint (inside (range B ∪ range A)) (inside (range B ∪ range R)) ∧
      inside (range B ∪ range A) ∪ inside (range B ∪ range R) = U \ range B := by
  have hC := hB.isJordanCurve_range_union_range hU hAi hA
  obtain ⟨z, hz⟩ := hC.nonempty_filledHull_sdiff
  have hcomp : connectedComponentIn (U \ range B) z = inside (range B ∪ range A) :=
    hB.connectedComponentIn_eq_filledHull_sdiff hU hb hJ hAi hA hz
  have hslit : z ∈ U \ range B := ⟨hH hz, fun h => hz.2 (Or.inl h)⟩
  obtain ⟨L, R, hLi, hRi, hcov, hint⟩ :=
    hJ.exists_injective_path_range_union_eq_and_inter_eq_pair
      hB.source_mem_frontier hB.target_mem_frontier hB.source_ne_target
  have hLf : range L ⊆ frontier U := hcov ▸ subset_union_left
  have hRf : range R ⊆ frontier U := hcov ▸ subset_union_right
  have hJL := hB.isJordanCurve_range_union_range hU hLi hLf
  have hJR := hB.isJordanCurve_range_union_range hU hRi hRf
  obtain ⟨hd, hu⟩ := hB.disjoint_and_union_filledHull_sdiff hU hb hJ hLi hRi hLf hRf hint
  rcases (hu.symm ▸ hslit : z ∈ inside (range B ∪ range L) ∪ inside (range B ∪ range R)) with hzL | hzR
  · exact ⟨R, finish_side hU hb hJ hB hA hC hcomp hLi hRi hcov hint hJL hJR hd hu hzL⟩
  · exact ⟨L, finish_side hU hb hJ hB hA hC hcomp hRi hLi
      ((union_comm _ _).trans hcov) ((inter_comm _ _).trans hint) hJR hJL hd.symm
      ((union_comm _ _).trans hu) hzR⟩

end Bolza.PaperSkeleton.MetricPants.PlanarCrosscutExhaustion.Hole
