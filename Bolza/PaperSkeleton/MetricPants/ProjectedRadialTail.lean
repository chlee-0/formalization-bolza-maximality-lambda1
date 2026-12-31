/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.MetricPants.SignedCollarBoundary
public import Bolza.PaperSkeleton.MetricPants.SignedCollarRadial

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.MetricPants.ProjectedRadialTail

open Set Topology Model Theta ClosedGeodesicsLoops
open MetricPants.ActualCollars MetricPants.LiftedSides MetricPants.BoundaryOrbits
open MetricPants.CutPieceCover MetricPants.CutArcLift MetricPants.CutSideHomeomorph
open MetricPants.CutCollarLift MetricPants.CutClosedCollar MetricPants.CutCollarTails
open MetricPants.SignedCuffPeriodCut MetricPants.SignedCollarBoundary MetricPants.SignedCollarRadial
open MetricPants.SeamLiftData MetricPants.SeamLiftTranslate MetricPants.ProjectedSeamDisjoint
open MetricPants.ActualLiftedSeamChambers
open scoped UpperHalfPlane

variable {X : GenusTwo} {l : Lengths} {D : PantsDecomposition X l}
variable {A : Collars D} {b : Bool} {z : ℍ}
variable {hz : X.val.projection z ∈ D.side b} {q : Adjacent A b}

/-- The real lift of a signed collar coordinate projects to the same
point as its angular class in the closed collar. -/
theorem closedCollar_eq_cutProject_rawPoint (T : InwardLift hz q) {R : ℝ}
    (hR : R < A.width) (r : Icc (0 : ℝ) R) (t : ℝ)
    (w : closure (piece X.val (D.side b) z)) (hw : w.val = rawPoint T r.val t) :
    closedCollar T hR (r, (t : UnitAddCircle)) = cutProject X.val _ w := by
  rcases r.property.1.eq_or_lt with hzero | hpos
  · rw [closedCollar_at_zero T hR r hzero.symm t, boundaryAt]
    apply congrArg (cutProject X.val (piece X.val (D.side b) z))
    apply Subtype.ext
    rw [hw, ← hzero]
  · let p := closedCollar T hR (r, (t : UnitAddCircle))
    have hp : p ∈ cutInterior X.val (piece X.val (D.side b) z) :=
      closedCollar_positive T hR (r, (t : UnitAddCircle)) hpos
    have hwC : w.val ∈ piece X.val (D.side b) z :=
      hw.symm ▸ rawPoint_mem_piece T hpos (r.property.2.trans_lt hR) t
    let v := cutProject X.val (piece X.val (D.side b) z) w
    have hv : v ∈ cutInterior X.val (piece X.val (D.side b) z) :=
      (projects_into_interior_iff X.val _ w).mpr hwC
    have he : forgetCut X.val _ p = forgetCut X.val _ v := by
      dsimp only [p, v]
      rw [closedCollar_at T hR (r, t), forget_rawClosed T hR (r, t), forgetCut_proj, hw]
      exact (projection_invariant X.val T.motion _).symm
    exact congrArg Subtype.val
      (sideView_injective X.val (S := D.side b) (z := z)
        (show sideView X.val ⟨p, hp⟩ = sideView X.val ⟨v, hv⟩ from Subtype.ext he))

private theorem align_start_axis (T : InwardLift hz q) (S : SeamLift A b z)
    (hq : cuffLabel hz S.startAxis = q) :
    ∃ k : PieceStabilizer D b z, (translate S k).startAxis.axis = T.boundary.axis := by
  have he : Quotient.mk (orbitSetoid A b z) S.startAxis = Quotient.mk _ T.boundary :=
    (orbitEquivAdjacent A b z hz).injective (hq.trans T.signed_label.symm)
  obtain ⟨_, k, hk⟩ := Quotient.exact he
  exact ⟨k, hk⟩

/-- The incident start of a projected seam contains the radial ray
through its foot throughout the chosen signed band. -/
theorem exists_projected_start_radial_tail (T : InwardLift hz q) (S : SeamLift A b z)
    (hq : cuffLabel hz S.startAxis = q) (hne : S.startAxis.axis ≠ S.endAxis.axis)
    {R : ℝ} (hR : R < A.width) (r₀ : Icc (0 : ℝ) R) (hr₀ : r₀.val = 0) :
    ∃ t : ℝ, closedCollar T hR (r₀, (t : UnitAddCircle)) = projectedSegment S 0 ∧
      ∀ r : Icc (0 : ℝ) R, closedCollar T hR (r, (t : UnitAddCircle)) ∈ range (projectedSegment S) := by
  obtain ⟨k, haxis⟩ := align_start_axis T S hq
  let L := translate S k
  have he (u : unitInterval) : projectedSegment L u = projectedSegment S u :=
    cutProject_moveClosed X.val _ k (S.segment u)
  have hne' : L.startAxis.axis ≠ L.endAxis.axis := fun h =>
    hne (Set.image_injective.mpr (k.val : ℍ ≃ᵢ ℍ).injective h)
  have hfoot : (L.segment 0).val ∈ T.boundary.axis := haxis ▸ L.segment_start
  obtain ⟨t, ht⟩ := (mem_axis_iff_rawPoint_zero T _).mp hfoot
  have h₀ : (L.segment 0).val = rawPoint T r₀.val t := by rw [hr₀, ht]
  refine ⟨t, (closedCollar_eq_cutProject_rawPoint T hR r₀ t (L.segment 0) h₀).trans (he 0), ?_⟩
  intro r
  obtain ⟨u, hu⟩ := (signed_start_seam_band_iff T L haxis hne' t ht r.property.1
    (r.property.2.trans_lt hR) t).mpr rfl
  exact ⟨u, (he u).symm.trans (closedCollar_eq_cutProject_rawPoint T hR r t (L.segment u) hu).symm⟩

end Bolza.PaperSkeleton.MetricPants.ProjectedRadialTail
