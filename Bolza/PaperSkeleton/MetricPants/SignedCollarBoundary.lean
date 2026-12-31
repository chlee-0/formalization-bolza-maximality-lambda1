/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.MetricPants.SignedCuffPeriodCut
public import Bolza.PaperSkeleton.MetricPants.CutCollarTails

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.MetricPants.SignedCollarBoundary

open Set Topology Model Theta ClosedGeodesicsLoops ThinPartFermiQuotient
open MetricPants.ActualCollars MetricPants.LiftedSides MetricPants.BoundaryOrbits MetricPants.FermiStrips
open MetricPants.CutPieceCover MetricPants.CutArcLift MetricPants.CutSideHomeomorph
open MetricPants.CutCollarLift MetricPants.CutClosedCollar MetricPants.CutCollarPeriod
open MetricPants.SignedCuffPeriodCut
open scoped UpperHalfPlane

variable {X : GenusTwo} {l : Lengths} {D : PantsDecomposition X l}
variable {A : Collars D} {b : Bool} {z : ℍ}
variable {hz : X.val.projection z ∈ D.side b} {q : Adjacent A b}

private theorem forget_boundaryAt_eq (T : InwardLift hz q) (t : ℝ) :
    forgetCut X.val (piece X.val (D.side b) z) (boundaryAt T t) =
      X.val.projection (chart (A.axis q.val.1) (signedRadius q.val.2 0, t)) := by
  unfold boundaryAt
  rw [forgetCut_proj]
  exact projection_invariant X.val T.motion _

/-- Forgetting the cut is injective on each individual signed cuff. -/
theorem forgetCut_injOn_signedBoundary (T : InwardLift hz q) :
    InjOn (forgetCut X.val (piece X.val (D.side b) z)) (signedBoundary hz q) := by
  intro x hx y hy h
  obtain ⟨s, rfl⟩ := (mem_signedBoundary_iff T x).mp hx
  obtain ⟨t, rfl⟩ := (mem_signedBoundary_iff T y).mp hy
  rw [forget_boundaryAt_eq T s, forget_boundaryAt_eq T t] at h
  have hr : |signedRadius q.val.2 0| < A.width := by
    rw [abs_signedRadius q.val.2 (le_refl 0)]
    exact A.positive
  obtain ⟨n, hn⟩ := projected_fermi_period q.val.1
    (p := (signedRadius q.val.2 0, s)) (p' := (signedRadius q.val.2 0, t)) hr hr h
  have ht : t = s + (n : ℝ) := congrArg Prod.snd hn
  have hcoords : ((0 : ℝ), t) = (0, s + (n : ℝ)) := Prod.ext rfl ht
  have he := (plane_projection_eq_iff (0, s) (0, t)).mpr ⟨n, hcoords⟩
  exact (boundaryAt_eq_iff T s t).mpr (congrArg (fun p : ℝ × UnitAddCircle => p.2) he)

theorem closedCollar_at_zero (T : InwardLift hz q) {R : ℝ} (hR : R < A.width)
    (r : Icc (0 : ℝ) R) (hr : r.val = 0) (t : ℝ) :
    closedCollar T hR (r, (t : UnitAddCircle)) = boundaryAt T t := by
  rw [closedCollar_at T hR (r, t)]
  apply forgetCut_injOn_signedBoundary T (rawClosed_boundary T hR (r, t) hr) (boundaryAt_mem T t)
  rw [forget_rawClosed T hR (r, t), forget_boundaryAt_eq T t]
  change X.val.projection (chart (A.axis q.val.1) (signedRadius q.val.2 r.val, t)) =
    X.val.projection (chart (A.axis q.val.1) (signedRadius q.val.2 0, t))
  rw [hr]

/-- Every point of the actual closed cut outside its interior belongs
to one of the signed cuffs, even when two signs share a surface cuff. -/
theorem cut_outside_interior_signed (hz : X.val.projection z ∈ D.side b) (p : Cut A b z)
    (hp : p ∉ cutInterior X.val (piece X.val (D.side b) z)) :
    ∃ q : Adjacent A b, p ∈ signedBoundary hz q := by
  obtain ⟨u, rfl⟩ := cutProject_surjective X.val (piece X.val (D.side b) z) p
  have hn : u.val ∉ piece X.val (D.side b) z :=
    fun hu => hp ((projects_into_interior_iff X.val _ u).mpr hu)
  have hf : u.val ∈ frontier (piece X.val (D.side b) z) := ⟨u.property, fun h => hn (interior_subset h)⟩
  rw [frontier_covered A b z] at hf
  obtain ⟨U, hU⟩ := mem_iUnion.mp hf
  exact ⟨orbitEquivAdjacent A b z hz (Quotient.mk _ U), U, rfl, u, hU, rfl⟩

end Bolza.PaperSkeleton.MetricPants.SignedCollarBoundary
