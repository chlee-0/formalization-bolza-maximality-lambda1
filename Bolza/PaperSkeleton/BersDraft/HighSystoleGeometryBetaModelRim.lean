/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaModelSides
public import Bolza.HyperellipticQuotientG9SeparatorEmbeddedSquareRim
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaModelRim

open Set Metric
open ThinPartFermi (Plane)
open TorusTwoHoledGeomMinimum (fourHoledRegion)
open HighSystoleGeometryBetaPartitionModel HighSystoleGeometryBetaModelSides
open HyperellipticQuotientG9SeparatorSquareWord
open HyperellipticQuotientG9SeparatorEmbeddedSquareRim
open HyperellipticQuotientG9SeparatorTorusPieces (Square)

def affinePoint (b : Bool) (q : Square) : Plane :=
  (partitionCenter b - 2 + 4 * (q.1 : ℝ), -2 + 4 * (q.2 : ℝ))

theorem affinePoint_continuous (b : Bool) : Continuous (affinePoint b) :=
  (continuous_const.add (continuous_const.mul (continuous_subtypeVal.comp continuous_fst))).prodMk
    (continuous_const.add (continuous_const.mul (continuous_subtypeVal.comp continuous_snd)))

private theorem affinePoint_injective (b : Bool) : Function.Injective (affinePoint b) := by
  intro u v he
  have h₁ := congrArg Prod.fst he
  have h₂ := congrArg Prod.snd he
  apply Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
  · change partitionCenter b - 2 + 4*(u.1 : ℝ) = partitionCenter b - 2 + 4*(v.1 : ℝ) at h₁
    linarith only [h₁]
  · change -2 + 4*(u.2 : ℝ) = -2 + 4*(v.2 : ℝ) at h₂
    linarith only [h₂]

/-- The actual four-edge traversal of the model partition rim. -/
def partitionLoop (b : Bool) : Path (affinePoint b (0,0)) (affinePoint b (0,0)) :=
  walk.map (affinePoint_continuous b)

theorem partitionLoop_half_open (b : Bool) :
    InjOn (partitionLoop b) {t : unitInterval | (t : ℝ) < 1} := by
  intro r hr s hs he
  have he' : affinePoint b (walk r) = affinePoint b (walk s) := he
  exact walk_half_open hr hs (affinePoint_injective b he')

private theorem box_bounds {b : Bool} {p : Plane} :
    p ∈ partitionBox b ↔
      (partitionCenter b-2 ≤ p.1 ∧ p.1 ≤ partitionCenter b+2) ∧
      (-2 ≤ p.2 ∧ p.2 ≤ 2) := by rw [partitionBox, closed_square_eq] <;> rfl

private theorem edge_iff (b : Bool) (q : Square) :
    affinePoint b q ∈ frontier (partitionBox b) ↔ q ∈ range walk := by
  rw [show frontier (partitionBox b) = partitionBox b \ interior (partitionBox b) from
    isClosed_closedBall.frontier_eq, mem_sdiff, box_bounds, partition_open_eq, walk_range]
  change ((partitionCenter b-2 ≤ (affinePoint b q).1 ∧
      (affinePoint b q).1 ≤ partitionCenter b+2) ∧
      (-2 ≤ (affinePoint b q).2 ∧ (affinePoint b q).2 ≤ 2)) ∧
    ¬ ((partitionCenter b-2 < (affinePoint b q).1 ∧
      (affinePoint b q).1 < partitionCenter b+2) ∧
      (-2 < (affinePoint b q).2 ∧ (affinePoint b q).2 < 2)) ↔ _
  simp only [affinePoint]
  have hx := q.1.property
  have hy := q.2.property
  have hclosed : (partitionCenter b-2 ≤ partitionCenter b-2+4*(q.1:ℝ) ∧
      partitionCenter b-2+4*(q.1:ℝ) ≤ partitionCenter b+2) ∧
      (-2 ≤ -2+4*(q.2:ℝ) ∧ -2+4*(q.2:ℝ) ≤ 2) :=
    ⟨⟨by linarith only [hx.1], by linarith only [hx.2]⟩,
      ⟨by linarith only [hy.1], by linarith only [hy.2]⟩⟩
  constructor
  · intro h
    by_contra hne
    have hx₀ : 0 < (q.1 : ℝ) := lt_of_le_of_ne hx.1
      (fun he => hne (Or.inl (Subtype.ext he.symm)))
    have hx₁ : (q.1 : ℝ) < 1 := lt_of_le_of_ne hx.2
      (fun he => hne (Or.inr (Or.inl (Subtype.ext he))))
    have hy₀ : 0 < (q.2 : ℝ) := lt_of_le_of_ne hy.1
      (fun he => hne (Or.inr (Or.inr (Or.inl (Subtype.ext he.symm)))))
    have hy₁ : (q.2 : ℝ) < 1 := lt_of_le_of_ne hy.2
      (fun he => hne (Or.inr (Or.inr (Or.inr (Subtype.ext he)))))
    exact h.2 ⟨⟨by linarith only [hx₀], by linarith only [hx₁]⟩,
      ⟨by linarith only [hy₀], by linarith only [hy₁]⟩⟩
  · intro h
    refine ⟨hclosed, fun hi => ?_⟩
    rcases h with h | h | h | h
    · have he : (q.1 : ℝ) = 0 := congrArg Subtype.val h
      linarith only [he, hi.1.1]
    · have he : (q.1 : ℝ) = 1 := congrArg Subtype.val h
      linarith only [he, hi.1.2]
    · have he : (q.2 : ℝ) = 0 := congrArg Subtype.val h
      linarith only [he, hi.2.1]
    · have he : (q.2 : ℝ) = 1 := congrArg Subtype.val h
      linarith only [he, hi.2.2]

theorem partitionLoop_range (b : Bool) :
    range (partitionLoop b) = frontier (partitionBox b) := by
  ext p
  constructor
  · rintro ⟨t, rfl⟩
    exact (edge_iff b (walk t)).mpr (mem_range_self t)
  · intro hp
    have hb : p ∈ partitionBox b := by
      have hclosed : IsClosed (partitionBox b) := isClosed_closedBall
      have hc := frontier_subset_closure hp
      rwa [hclosed.closure_eq] at hc
    obtain ⟨hx, hy⟩ := box_bounds.mp hb
    let q : Square :=
      (⟨(p.1 - (partitionCenter b-2))/4, ⟨by linarith only [hx.1], by linarith only [hx.2]⟩⟩,
       ⟨(p.2+2)/4, ⟨by linarith only [hy.1], by linarith only [hy.2]⟩⟩)
    have he : affinePoint b q = p := by
      apply Prod.ext <;> dsimp only [affinePoint, q] <;> ring
    have hq : affinePoint b q ∈ frontier (partitionBox b) := by rwa [he]
    obtain ⟨t, ht⟩ := (edge_iff b q).mp hq
    exact ⟨t, (congrArg (affinePoint b) ht).trans he⟩

end Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaModelRim
