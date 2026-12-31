/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.MetricPants.SignedCuffPeriodCut

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.MetricPants.ActualSideClosureBoundary

open Set Topology Model Theta ClosedGeodesicsLoops ThinPartFermiQuotient
open MetricPants.ActualCollars MetricPants.BoundaryOrbits MetricPants.CuffLifts
open MetricPants.CutArcLift MetricPants.CutClosedCollar MetricPants.CutCollarLift
open MetricPants.CutCollarPeriod MetricPants.CutPieceCover MetricPants.CutSideHomeomorph
open MetricPants.FermiStrips MetricPants.LiftedSides MetricPants.SignedCuffPeriodCut
open scoped UpperHalfPlane

variable {X : GenusTwo} {l : Lengths} {D : PantsDecomposition X l}
variable {A : Collars D} {b : Bool} {z : ℍ}
variable {hz : X.val.projection z ∈ D.side b} {c : Adjacent A b}

theorem exists_mem_signedBoundary (hz : X.val.projection z ∈ D.side b)
    {p : Cut A b z} (hp : p ∉ cutInterior X.val (piece X.val (D.side b) z)) :
    ∃ c : Adjacent A b, p ∈ signedBoundary hz c := by
  obtain ⟨u, rfl⟩ := cutProject_surjective X.val (piece X.val (D.side b) z) p
  have hu : u.val ∈ frontier (piece X.val (D.side b) z) := by
    rw [(piece_open (D.openSide b)).frontier_eq]
    exact ⟨u.property, fun h => hp ((projects_into_interior_iff X.val _ u).mpr h)⟩
  rw [frontier_covered A b z] at hu
  obtain ⟨U, hU⟩ := mem_iUnion.mp hu
  exact ⟨_, (projects_into_signed_boundary_iff hz _ u).mpr ⟨U, rfl, hU⟩⟩

private theorem forget_boundaryAt_eq (T : InwardLift hz c) (t : ℝ) :
    forgetCut X.val (piece X.val (D.side b) z) (boundaryAt T t) =
      X.val.projection (chart (A.axis c.val.1) (signedRadius c.val.2 0, t)) := by
  unfold boundaryAt
  rw [forgetCut_proj]
  exact projection_invariant X.val T.motion _

/-- The zero-radius circle of a signed collar projects to its labelled ambient cuff. -/
theorem forget_mem_cuff (T : InwardLift hz c) {p : Cut A b z} (hp : p ∈ signedBoundary hz c) :
    forgetCut X.val (piece X.val (D.side b) z) p ∈ range (D.curves c.val.1).path := by
  obtain ⟨t, rfl⟩ := (mem_signedBoundary_iff T p).mp hp
  rw [forget_boundaryAt_eq, ← projected_carrier A.deck]
  apply mem_image_of_mem
  apply (chart_carrier (A.axis c.val.1) _).mpr
  change signedRadius c.val.2 0 = 0
  cases c.val.2 <;> simp [signedRadius]

/-- Each signed boundary circle maps injectively to its ambient cuff by the collar period. -/
theorem forget_injOn_signedBoundary (T : InwardLift hz c) :
    InjOn (forgetCut X.val (piece X.val (D.side b) z)) (signedBoundary hz c) := by
  intro p hp p' hp' he
  obtain ⟨s, rfl⟩ := (mem_signedBoundary_iff T p).mp hp
  obtain ⟨t, rfl⟩ := (mem_signedBoundary_iff T p').mp hp'
  simp only [forget_boundaryAt_eq] at he
  have hr : |signedRadius c.val.2 0| < A.width := by
    rw [abs_signedRadius c.val.2 (le_refl 0)]
    exact A.positive
  obtain ⟨n, hn⟩ := projected_fermi_period c.val.1
    (p := (signedRadius c.val.2 0, s)) (p' := (signedRadius c.val.2 0, t)) hr hr he
  have ht : t = s + (n : ℝ) := congrArg Prod.snd hn
  have hcoords : ((0 : ℝ), t) = (0, s + (n : ℝ)) := Prod.ext rfl ht
  have hangle := (plane_projection_eq_iff (0, s) (0, t)).mpr ⟨n, hcoords⟩
  exact (boundaryAt_eq_iff T s t).mpr (congrArg (fun p : ℝ × UnitAddCircle => p.2) hangle)

theorem forget_mem_side_iff (T : ∀ c : Adjacent A b, InwardLift hz c) (p : Cut A b z) :
    forgetCut X.val (piece X.val (D.side b) z) p ∈ D.side b ↔
      p ∈ cutInterior X.val (piece X.val (D.side b) z) := by
  constructor
  · intro h
    by_contra hp
    obtain ⟨c, hc⟩ := exists_mem_signedBoundary (A := A) hz hp
    have hu : forgetCut X.val (piece X.val (D.side b) z) p ∈ D.side false ∪ D.side true := by
      cases b
      · exact Or.inl h
      · exact Or.inr h
    rw [D.complement] at hu
    exact hu (mem_iUnion.mpr ⟨c.val.1, forget_mem_cuff (T c) hc⟩)
  · intro hp
    exact (sideView X.val (S := D.side b) (z := z) ⟨p, hp⟩).property

end Bolza.PaperSkeleton.MetricPants.ActualSideClosureBoundary
