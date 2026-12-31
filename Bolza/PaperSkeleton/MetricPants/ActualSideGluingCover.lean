/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.MetricPants.ActualChamberLifts
public import Bolza.PaperSkeleton.MetricPants.SignedSeamBandFeet

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.MetricPants.ActualSideGluingCover

open Set Topology Model Theta
open MetricPants.ActualCollars MetricPants.CutCollarLift MetricPants.CutArcLift
open MetricPants.CutPieceCover MetricPants.LiftedSides MetricPants.CollarCompressionMap
open MetricPants.SeamLiftData MetricPants.ProjectedSeamDisjoint MetricPants.SignedSeamBandFeet
open MetricPants.SeamComplementCover MetricPants.SeamChamberOrbits
open MetricPants.LabelledSeamWalk MetricPants.PlanarCuffsChart MetricPants.PlanarCuffs
open MetricPants.SignedCuffPeriodCut
open MetricPants.ActualLiftedSeamChambers MetricPants.ActualChamberLiftsComplement
open MetricPants.CompressedJordanWalks (cutToComplex)
open MetricPants.EndComparison (Width)
open scoped UpperHalfPlane

variable {X : GenusTwo} {l : Lengths} {D : PantsDecomposition X l}
variable {A : Collars D} {b : Bool} {z : ℍ}
variable {hz : X.val.projection z ∈ D.side b}

def closedSeams (S : Fin 3 → SeamLift A b z) : Set (BaseCut D b z) :=
  ⋃ i, range (projectedSegment (S i))

def openSeams (S : Fin 3 → SeamLift A b z) : Set (BaseCut D b z) :=
  ⋃ i, projectedSegment (S i) '' Ioo (0 : unitInterval) 1

theorem cutInterior_inter_closedSeams (hz : X.val.projection z ∈ D.side b)
    (S : Fin 3 → SeamLift A b z) :
    cutInterior X.val (piece X.val (D.side b) z) ∩ closedSeams S = openSeams S := by
  ext x
  constructor
  · rintro ⟨hx, h⟩
    obtain ⟨i, v, rfl⟩ := mem_iUnion.mp h
    have hv0 : (0 : unitInterval) ≠ v := by
      intro he
      have hx' : projectedSegment (S i) 0 ∈ cutInterior X.val (piece X.val (D.side b) z) :=
        he.symm ▸ hx
      exact signedBoundary_outside hz _ (projectedSegment_start_mem_signed (hz := hz) (S i)) hx'
    have hv1 : v ≠ (1 : unitInterval) := by
      intro he
      have hx' : projectedSegment (S i) 1 ∈ cutInterior X.val (piece X.val (D.side b) z) :=
        he ▸ hx
      exact signedBoundary_outside hz _ (projectedSegment_end_mem_signed (hz := hz) (S i)) hx'
    have h0 : (0 : unitInterval) < v := lt_of_le_of_ne v.property.1 hv0
    have h1 : v < (1 : unitInterval) := lt_of_le_of_ne v.property.2 hv1
    exact mem_iUnion.mpr ⟨i, v, ⟨h0, h1⟩, rfl⟩
  · intro h
    obtain ⟨i, v, hv, rfl⟩ := mem_iUnion.mp h
    exact ⟨(projects_into_interior_iff X.val _ ((S i).segment v)).mpr ((S i).segment_proper v hv),
      mem_iUnion.mpr ⟨i, v, rfl⟩⟩

/-- The same two projected chambers exhaust the complement, and their
projected closures meet exactly in the closed seams. -/
theorem projected_cover
    (q : Fin 3 ≃ Adjacent A b) (T : ∀ c : Adjacent A b, InwardLift hz c)
    (R : Width) (hR : R.val < A.width) (e : D.side b ≃ₜ interior pantsRegion)
    (S : Fin 3 → SeamLift A b z) (s t : Fin 3 → ℝ)
    (hst : ∀ i, s i < t i) (hts : ∀ i, t i < s i + 1)
    (hStart : ∀ i, cuffLabel hz (S i).startAxis = q i)
    (hEnd : ∀ i, cuffLabel hz (S i).endAxis = q (i + 1))
    (hs : ∀ i, boundaryAt (T (q i)) (s i) = incoming S i)
    (ht : ∀ i, boundaryAt (T (q i)) (t i) = outgoing S i)
    (he : ∀ i, IsEmbedding (projectedSegment (S i)))
    (hd : Pairwise (fun i j => Disjoint (range (projectedSegment (S i)))
      (range (projectedSegment (S j)))))
    (f : Adjacent A b ≃ Fin 3) (H : PlanarCuffRegions T R hR e f) :
    ∃ v₀ v₁ : closure (piece X.val (D.side b) z),
      v₀.val ∈ liftedCutDomain S ∧ v₁.val ∈ liftedCutDomain S ∧
      let V₀ := projects D b z (chamber S v₀.val)
      let V₁ := projects D b z (chamber S v₁.val)
      V₀ ∪ V₁ = seamComplement S ∧
      closure V₀ ∩ closure V₁ = closedSeams S ∧
      ∀ w : closure (piece X.val (D.side b) z), w.val ∈ liftedCutDomain S →
        projects D b z (chamber S w.val) = V₀ ∨ projects D b z (chamber S w.val) = V₁ := by
  let F := cutToComplex T R hR e
  have hf : Function.Injective F := (cutChart_embedding T R hR e).injective
  have hW := chart_seamComplement T R hR e H S
  obtain ⟨a₀, a₁, _, _, _, _, _, hU, _, _, hI, hc₀, hc₁, _, _, _,
    ⟨v₀, hv₀, hp₀⟩, ⟨v₁, hv₁, hp₁⟩, hall, _⟩ :=
    ActualChamberLifts.actual_chamber_lifts q T R hR e S s t hst hts hStart hEnd hs ht he hd f H
  refine ⟨v₀, v₁, hv₀, hv₁, ?_⟩
  rw [hp₀, hp₁]
  refine ⟨?_, ?_, fun w hw => (hall w hw).1⟩
  · rw [← preimage_union, hU, ← hW]
    exact preimage_image_eq (seamComplement S) hf
  · rw [hc₀, hc₁, ← preimage_inter, hI]
    have hL : (⋃ i, range (F ∘ projectedSegment (S i))) = F '' closedSeams S := by
      rw [closedSeams, image_iUnion]
      simp only [range_comp]
    change F ⁻¹' (⋃ i, range (F ∘ projectedSegment (S i))) = closedSeams S
    rw [hL]
    exact preimage_image_eq (closedSeams S) hf

/-- The cut interior consists of the two open chamber projections and the
three projected seams with their cuff endpoints removed. -/
theorem cutInterior_eq_union
    (q : Fin 3 ≃ Adjacent A b) (T : ∀ c : Adjacent A b, InwardLift hz c)
    (R : Width) (hR : R.val < A.width) (e : D.side b ≃ₜ interior pantsRegion)
    (S : Fin 3 → SeamLift A b z) (s t : Fin 3 → ℝ)
    (hst : ∀ i, s i < t i) (hts : ∀ i, t i < s i + 1)
    (hStart : ∀ i, cuffLabel hz (S i).startAxis = q i)
    (hEnd : ∀ i, cuffLabel hz (S i).endAxis = q (i + 1))
    (hs : ∀ i, boundaryAt (T (q i)) (s i) = incoming S i)
    (ht : ∀ i, boundaryAt (T (q i)) (t i) = outgoing S i)
    (he : ∀ i, IsEmbedding (projectedSegment (S i)))
    (hd : Pairwise (fun i j => Disjoint (range (projectedSegment (S i)))
      (range (projectedSegment (S j)))))
    (f : Adjacent A b ≃ Fin 3) (H : PlanarCuffRegions T R hR e f) :
    ∃ v₀ v₁ : closure (piece X.val (D.side b) z),
      v₀.val ∈ liftedCutDomain S ∧ v₁.val ∈ liftedCutDomain S ∧
      cutInterior X.val (piece X.val (D.side b) z) =
        (projects D b z (chamber S v₀.val) ∪ projects D b z (chamber S v₁.val)) ∪ openSeams S := by
  obtain ⟨v₀, v₁, hv₀, hv₁, hcover, _, _⟩ :=
    projected_cover q T R hR e S s t hst hts hStart hEnd hs ht he hd f H
  refine ⟨v₀, v₁, hv₀, hv₁, ?_⟩
  rw [hcover, ← cutInterior_inter_closedSeams hz S]
  change _ = (_ \ closedSeams S) ∪ (_ ∩ closedSeams S)
  ext x
  simp only [mem_union, mem_diff, mem_inter_iff]
  tauto

end Bolza.PaperSkeleton.MetricPants.ActualSideGluingCover
