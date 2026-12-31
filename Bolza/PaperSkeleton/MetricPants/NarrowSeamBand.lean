/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.MetricPants.IncidentSeamBand

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.MetricPants.NarrowSeamBand

open Set Topology Model Theta
open MetricPants.ActualCollars MetricPants.EndComparison
open MetricPants.CutArcLift MetricPants.CutCollarLift MetricPants.CutClosedCollar
open MetricPants.TrimmedCollarBands MetricPants.CollarBandAvoidance MetricPants.ClosedCollarWidth
open MetricPants.SignedSeamBandFeet MetricPants.IncidentSeamBand
open MetricPants.SeamLiftData MetricPants.ProjectedSeamDisjoint
open scoped UpperHalfPlane

variable {X : GenusTwo} {l : Lengths} {D : PantsDecomposition X l}
variable {A : Collars D} {b : Bool} {z : ℍ}
variable {hz : X.val.projection z ∈ D.side b} {q : Adjacent A b}

private theorem narrowBand_start (T : InwardLift hz q) (R : Width) (hR : R.val < A.width)
    (S : SeamLift A b z) (hS : IsEmbedding (projectedSegment S))
    (hStart : cuffLabel hz S.startAxis = q) (hEnd : cuffLabel hz S.endAxis ≠ q) :
    ∃ δ : Width, δ.val < R.val ∧
      ∀ u : Icc (0 : ℝ) R.val × UnitAddCircle, u.1.val ≤ δ.val →
        (closedCollar T hR u ∈ range (projectedSegment S) ↔
          collarFoot T R hR u.2 ∈ range (projectedSegment S)) := by
  obtain ⟨δ, hδ, θ, _, h⟩ := exists_start_band_trace T R hR S hS hStart hEnd
  refine ⟨δ, hδ, fun u hu => (h u hu).trans ?_⟩
  exact (h (⟨0, le_rfl, R.property.le⟩, u.2) δ.property.le).symm

/-- In a narrow band around any signed cuff, a radius lies on the
projected seam exactly when the foot at that angle lies on the seam.
The nonincident case gives an empty trace. -/
theorem exists_narrowBand_seam_iff (T : InwardLift hz q) (R : Width) (hR : R.val < A.width)
    (S : SeamLift A b z) (hS : IsEmbedding (projectedSegment S))
    (hne : cuffLabel hz S.startAxis ≠ cuffLabel hz S.endAxis) :
    ∃ δ : Width, δ.val < R.val ∧
      ∀ u : Icc (0 : ℝ) R.val × UnitAddCircle, u.1.val ≤ δ.val →
        (closedCollar T hR u ∈ range (projectedSegment S) ↔
          collarFoot T R hR u.2 ∈ range (projectedSegment S)) := by
  by_cases hStart : cuffLabel hz S.startAxis = q
  · exact narrowBand_start T R hR S hS hStart (fun h => hne (hStart.trans h.symm))
  by_cases hEnd : cuffLabel hz S.endAxis = q
  · have hrev : IsEmbedding (projectedSegment S.reverse) :=
      hS.comp unitInterval.symmHomeomorph.isEmbedding
    obtain ⟨δ, hδ, h⟩ := narrowBand_start T R hR S.reverse hrev hEnd hStart
    rw [range_projectedSegment_reverse S] at h
    exact ⟨δ, hδ, h⟩
  · have hd : Disjoint (signedBoundary hz q) (range (projectedSegment S)) := by
      apply disjoint_left.mpr
      rintro _ hp ⟨t, rfl⟩
      rcases (projectedSegment_mem_signed_iff (hz := hz) (q := q) S t).mp hp with
        ⟨_, h⟩ | ⟨_, h⟩
      · exact hStart h.symm
      · exact hEnd h.symm
    obtain ⟨δ, hδ, havoid⟩ := exists_closedBand_disjoint_compact T R hR
      (range (projectedSegment S)) (isCompact_range hS.continuous) hd
    refine ⟨δ, hδ, fun u hu => ?_⟩
    exact ⟨fun h => False.elim (disjoint_left.mp havoid ⟨u, hu, rfl⟩ h),
      fun h => False.elim (disjoint_left.mp hd (collarFoot_mem_signed T R hR u.2) h)⟩

end Bolza.PaperSkeleton.MetricPants.NarrowSeamBand
