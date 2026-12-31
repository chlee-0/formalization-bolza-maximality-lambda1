/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.MetricPants.ClosedCollarWidth
public import Bolza.PaperSkeleton.MetricPants.ProjectedSeamDisjoint

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.MetricPants.SignedSeamBandFeet

open Set Topology Model Theta
open MetricPants.ActualCollars MetricPants.EndComparison MetricPants.LiftedSides
open MetricPants.CutArcLift MetricPants.CutCollarLift MetricPants.CutCollarTails
open MetricPants.ClosedCollarWidth MetricPants.SeamLiftData MetricPants.ProjectedSeamDisjoint
open scoped UpperHalfPlane

variable {X : GenusTwo} {l : Lengths} {D : PantsDecomposition X l}
variable {A : Collars D} {b : Bool} {z : ℍ}
variable {hz : X.val.projection z ∈ D.side b} {q : Adjacent A b}

theorem projectedSegment_start_mem_signed (S : SeamLift A b z) :
    projectedSegment S 0 ∈ signedBoundary hz (cuffLabel hz S.startAxis) :=
  (projects_into_signed_boundary_iff hz _ (S.segment 0)).mpr ⟨S.startAxis, rfl, S.segment_start⟩

theorem projectedSegment_end_mem_signed (S : SeamLift A b z) :
    projectedSegment S 1 ∈ signedBoundary hz (cuffLabel hz S.endAxis) :=
  (projects_into_signed_boundary_iff hz _ (S.segment 1)).mpr ⟨S.endAxis, rfl, S.segment_end⟩

theorem projectedSegment_mem_signed_iff (S : SeamLift A b z) (t : unitInterval) :
    projectedSegment S t ∈ signedBoundary hz q ↔
      (t = 0 ∧ q = cuffLabel hz S.startAxis) ∨ (t = 1 ∧ q = cuffLabel hz S.endAxis) := by
  constructor
  · intro h
    rcases t.property.1.eq_or_lt with h₀ | h₀
    · have ht : t = 0 := Subtype.ext h₀.symm
      refine Or.inl ⟨ht, ?_⟩
      by_contra hn
      exact disjoint_left.mp (signedBoundary_disjoint hz hn) (ht ▸ h)
        (projectedSegment_start_mem_signed (hz := hz) S)
    · rcases t.property.2.lt_or_eq with h₁ | h₁
      · have hi := S.segment_proper t ⟨h₀, h₁⟩
        exact False.elim (signedBoundary_outside hz q h
          ((projects_into_interior_iff X.val _ (S.segment t)).mpr hi))
      · have ht : t = 1 := Subtype.ext h₁
        refine Or.inr ⟨ht, ?_⟩
        by_contra hn
        exact disjoint_left.mp (signedBoundary_disjoint hz hn) (ht ▸ h)
          (projectedSegment_end_mem_signed (hz := hz) S)
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact projectedSegment_start_mem_signed S
    · exact projectedSegment_end_mem_signed S

theorem collarFoot_mem_signed (T : InwardLift hz q) (R : Width) (hR : R.val < A.width)
    (θ : UnitAddCircle) : collarFoot T R hR θ ∈ signedBoundary hz q :=
  closedCollar_boundary T hR _ rfl

/-- An incident angle is identified by the actual endpoint on the
corresponding signed cuff. -/
theorem collarFoot_mem_projectedSegment_iff (T : InwardLift hz q) (R : Width)
    (hR : R.val < A.width) (S : SeamLift A b z) (θ : UnitAddCircle) :
    collarFoot T R hR θ ∈ range (projectedSegment S) ↔
      (q = cuffLabel hz S.startAxis ∧ collarFoot T R hR θ = projectedSegment S 0) ∨
      (q = cuffLabel hz S.endAxis ∧ collarFoot T R hR θ = projectedSegment S 1) := by
  constructor
  · rintro ⟨t, ht⟩
    rcases (projectedSegment_mem_signed_iff (hz := hz) (q := q) S t).mp
        (ht.symm ▸ collarFoot_mem_signed T R hR θ) with ⟨rfl, h⟩ | ⟨rfl, h⟩
    · exact Or.inl ⟨h, ht.symm⟩
    · exact Or.inr ⟨h, ht.symm⟩
  · rintro (⟨_, h⟩ | ⟨_, h⟩)
    · exact ⟨0, h.symm⟩
    · exact ⟨1, h.symm⟩

theorem range_projectedSegment_reverse (S : SeamLift A b z) :
    range (projectedSegment S.reverse) = range (projectedSegment S) := by
  ext p
  constructor
  · rintro ⟨t, ht⟩
    exact ⟨unitInterval.symm t, ht⟩
  · rintro ⟨t, ht⟩
    exact ⟨unitInterval.symm t, (congrArg (projectedSegment S) (unitInterval.symm_symm t)).trans ht⟩

end Bolza.PaperSkeleton.MetricPants.SignedSeamBandFeet
