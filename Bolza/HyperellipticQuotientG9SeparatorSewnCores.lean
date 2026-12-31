/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.HyperellipticQuotientG9SeparatorAlignedCore
public import Bolza.HyperellipticQuotientG9SeparatorRadialHandle
public import Bolza.HyperellipticQuotientG9SeparatorGeneratorMarks
import all Bolza.HyperellipticQuotientG9SeparatorGeneratorMarks
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.HyperellipticQuotientG9SeparatorSewnCores

open Set Topology Bolza.PaperSkeleton.Model
open Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsCircleInterval (circlePoint)
open Bolza.PeakMarkedChart.OverlapBands Bolza.PeakMarkedChart.OverlapHandles
open Bolza.PeakMarkedChart.HandleQuotient
open HyperellipticQuotientG9SeparatorCrossingPair HyperellipticQuotientG9SeparatorMarkedOverlap
open HyperellipticQuotientG9SeparatorCollarBands
open HyperellipticQuotientG9SeparatorTorusArcs HyperellipticQuotientG9SeparatorTorusPieces
open HyperellipticQuotientG9SeparatorSewnTorus HyperellipticQuotientG9SeparatorSquareWord
open HyperellipticQuotientG9SeparatorGeneratorMarks
open HyperellipticQuotientG9SeparatorProjectedBoundary
open HyperellipticQuotientG9SeparatorAlignedCore HyperellipticQuotientG9SeparatorRadialHandle

variable {X : GenusTwo} {P : CrossingPair X} {U : Set X.val.carrier}

private theorem vertical_on_pieces (t : unitInterval) :
    (∃ u : unitInterval, vertical t = modelPoint (Sum.inl (mid, u))) ∨
      (∃ u : unitInterval, vertical t = modelPoint (Sum.inr (Sum.inl (mid, u)))) := by
  have hn : near mid = circlePoint (1 / 4) := by
    apply congrArg circlePoint
    change (1 / 2 : ℝ) / 2 = 1 / 4
    norm_num
  have head := (generator_coordinates t).2
  have hu : circlePoint (5 / 4 - t.val) ∈ range near ∪ range far :=
    arcs_cover.symm ▸ mem_univ _
  rcases hu with ⟨u, hu⟩ | ⟨u, hu⟩
  · exact Or.inl ⟨u, Subtype.ext (head.trans (Prod.ext hn.symm hu.symm))⟩
  · exact Or.inr ⟨u, Subtype.ext (head.trans (Prod.ext hn.symm hu.symm))⟩

private theorem horizontal_on_pieces (t : unitInterval) :
    (∃ u : unitInterval, horizontal t = modelPoint (Sum.inl (u, mid))) ∨
      (∃ u : unitInterval, horizontal t = modelPoint (Sum.inr (Sum.inr (mid, u)))) := by
  have hn : near mid = circlePoint (1 / 4) := by
    apply congrArg circlePoint
    change (1 / 2 : ℝ) / 2 = 1 / 4
    norm_num
  have head := (generator_coordinates t).1
  have hu : circlePoint (5 / 4 - t.val) ∈ range near ∪ range far :=
    arcs_cover.symm ▸ mem_univ _
  rcases hu with ⟨u, hu⟩ | ⟨u, hu⟩
  · exact Or.inl ⟨u, Subtype.ext (head.trans (Prod.ext hu.symm hn.symm))⟩
  · exact Or.inr ⟨u, Subtype.ext (head.trans (Prod.ext hu.symm hn.symm))⟩

private theorem patch_on_core {Y : Type*} [TopologicalSpace Y] {A : Set Y}
    {q : C(unitInterval × unitInterval, Y)} (D : AlignedBand A q) (u : unitInterval) :
    ∃ θ : UnitAddCircle, q (mid, u) = (D.chart (mid, θ)).val := by
  let w := D.chart.symm ⟨q (mid, u), D.inside (mid, u)⟩
  have hw : w.1 = mid := D.transverse (mid, u)
  refine ⟨w.2, ?_⟩
  calc
    q (mid, u) = (D.chart w).val :=
      (congrArg Subtype.val (D.chart.apply_symm_apply ⟨q (mid, u), D.inside (mid, u)⟩)).symm
    _ = (D.chart (mid, w.2)).val :=
      congrArg (fun v : unitInterval × UnitAddCircle => (D.chart v).val) (Prod.ext hw rfl)

/-- Choose the sewn chart so that the coordinate periods lie on the
original geodesics, with their basepoint at the actual crossing. -/
theorem exists_sewn_core_chart (M : MarkedOverlap P U) :
    ∃ E : region M ≃ₜ squareTorus, projectModel E (squareBase 1) = P.center ∧
      range (projectPath E vertical) ⊆ range P.first.path ∧
      range (projectPath E horizontal) ⊆ range P.second.path := by
  obtain ⟨D, hD⟩ := exists_aligned_core M.first M.positive_r M.narrow_r (patch M)
    (fun w => ((patch_range M).subset (mem_range_self w)).1)
    (fun w p hp => M.first_coordinate (squarePoint M w) p hp)
  obtain ⟨D', hD'⟩ := exists_aligned_core M.second M.positive_s M.narrow_s (swappedPatch M)
    (fun w => ((patch_range M).subset (mem_range_self (w.2, w.1))).2)
    (fun w p hp => M.second_coordinate (squarePoint M (w.2, w.1)) p hp)
  obtain ⟨H, hHr, hH⟩ := exists_radial_labelled_handle D (patch_injective M)
  obtain ⟨K, hKr, hK⟩ := exists_radial_labelled_handle D' (swappedPatch_injective M)
  obtain ⟨E, hE⟩ := exists_marked_torus_homeomorph M H K hH hK
  have hp (p : Pieces) : projectModel E (modelPoint p) = assembled M H K p := by
    change (E.symm (modelPoint p)).val = _
    rw [← hE p, E.symm_apply_apply] <;> rfl
  refine ⟨E, ?_, ?_, ?_⟩
  · rw [← model_mid, hp]
    exact M.center _ (Prod.ext (mid_radial M.r M.positive_r) (mid_radial M.s M.positive_s))
  · rintro _ ⟨t, rfl⟩
    change projectModel E (vertical t) ∈ range P.first.path
    rcases vertical_on_pieces t with ⟨u, hu⟩ | ⟨u, hu⟩
    · rw [hu, hp]
      obtain ⟨θ, hθ⟩ := patch_on_core D u
      change patch M (mid, u) ∈ range P.first.path
      rw [hθ]
      exact hD θ
    · rw [hu, hp]
      obtain ⟨θ, hθ⟩ := hHr (mid, u)
      change H.map (mid, u) ∈ range P.first.path
      rw [hθ]
      exact hD θ
  · rintro _ ⟨t, rfl⟩
    change projectModel E (horizontal t) ∈ range P.second.path
    rcases horizontal_on_pieces t with ⟨u, hu⟩ | ⟨u, hu⟩
    · rw [hu, hp]
      obtain ⟨θ, hθ⟩ := patch_on_core D' u
      change swappedPatch M (mid, u) ∈ range P.second.path
      rw [hθ]
      exact hD' θ
    · rw [hu, hp]
      obtain ⟨θ, hθ⟩ := hKr (mid, u)
      change K.map (mid, u) ∈ range P.second.path
      rw [hθ]
      exact hD' θ

end Bolza.HyperellipticQuotientG9SeparatorSewnCores
