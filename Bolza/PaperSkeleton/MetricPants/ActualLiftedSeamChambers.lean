/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.MetricPants.SignedSeamSystem
public import Bolza.PaperSkeleton.MetricPants.ProperReferenceArcs
public import Bolza.PaperSkeleton.MetricPants.SeamChordTrace
public import Bolza.PaperSkeleton.MetricPants.NativeSeamChambers
public import Bolza.PaperSkeleton.MetricPants.DeckSeamLocalFiniteness

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.MetricPants.ActualLiftedSeamChambers

open Set Topology Model Theta HyperbolicPolygons.Lines
open MetricPants.ActualCollars MetricPants.BoundaryOrbits MetricPants.LiftedSides
open MetricPants.LiftedPieceConvex MetricPants.LiftedSupports MetricPants.IncidentSeamChords
open MetricPants.SeamLiftData MetricPants.SeamLiftTranslate MetricPants.SeamChordTrace
open MetricPants.NativeSeamChambers MetricPants.DeckSeamLocalFiniteness
open MetricPants.SignedSeamSystem MetricPants.ProperReferenceArcs MetricPants.ProjectedSeamDisjoint
open scoped UpperHalfPlane

variable {X : GenusTwo} {l : Lengths} {D : PantsDecomposition X l}
variable {A : Collars D} {b : Bool} {z : ℍ}

abbrev PieceStabilizer (D : PantsDecomposition X l) (b : Bool) (z : ℍ) :=
  stabilizer X.val (piece X.val (D.side b) z)

def seamPath (S : SeamLift A b z) : C(unitInterval, ℍ) :=
  ⟨fun t => (S.segment t).val, continuous_subtypeVal.comp S.segment.continuous⟩

theorem closed_piece_inter_lifted_seam (S : SeamLift A b z)
    (hz : X.val.projection z ∈ D.side b) (hne : S.startAxis.axis ≠ S.endAxis.axis) :
    closure (piece X.val (D.side b) z) ∩ S.line.carrier = range (seamPath S) := by
  have hends : (S.segment 0).val ≠ (S.segment 1).val := fun he =>
    hne (axes_eq_of_common_point S.startAxis S.endAxis S.segment_start (he.symm ▸ S.segment_end))
  have h := closed_piece_inter_seam S.startAxis S.endAxis S.startLine S.endLine S.line
    S.start_carrier S.end_carrier hz hne S.segment_start S.segment_end
    (S.segment_on_line 0) (S.segment_on_line 1)
  have hpath : range (seamPath S) = range (ThinPartNativeHalfspaces.pathPoint
      (S.segment 0).val (S.segment 1).val) := by
    apply range_eq_of_endpoints_on_chord (seamPath S) hends rfl rfl
    rintro _ ⟨t, rfl⟩
    have hmem : (seamPath S) t ∈ closure (piece X.val (D.side b) z) ∩ S.line.carrier :=
      ⟨(S.segment t).property, S.segment_on_line t⟩
    exact h ▸ hmem
  exact h.trans hpath.symm

def liftedCutDomain (S : Fin 3 → SeamLift A b z) : Set ℍ :=
  piece X.val (D.side b) z \
    ⋃ j : Fin 3 × PieceStabilizer D b z,
      translateFamily X.val _ (fun i => range (seamPath (S i))) j

def seamWall (S : Fin 3 → SeamLift A b z) (j : Fin 3 × PieceStabilizer D b z) : GeodesicLine :=
  (translate (S j.1) j.2).line

theorem liftedCutDomain_open (S : Fin 3 → SeamLift A b z) : IsOpen (liftedCutDomain S) :=
  deck_seam_complement_open X.val _ (fun i => range (seamPath (S i)))
    (fun i => isCompact_range (seamPath (S i)).continuous) (piece_open (D.openSide b))

private theorem translateFamily_eq_lifted_trace (S : Fin 3 → SeamLift A b z)
    (j : Fin 3 × PieceStabilizer D b z) :
    translateFamily X.val _ (fun i => range (seamPath (S i))) j = range (seamPath (translate (S j.1) j.2)) := by
  ext w
  constructor
  · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
    exact ⟨t, rfl⟩
  · rintro ⟨t, rfl⟩
    exact ⟨seamPath (S j.1) t, mem_range_self t, rfl⟩

private theorem liftedCutDomain_eq_removedLines (S : Fin 3 → SeamLift A b z)
    (hz : X.val.projection z ∈ D.side b) (hne : ∀ i, (S i).startAxis.axis ≠ (S i).endAxis.axis) :
    liftedCutDomain S = removedLines (piece X.val (D.side b) z) (seamWall S) := by
  unfold liftedCutDomain
  apply removedSegments_eq_removedLines
  intro j
  let T := translate (S j.1) j.2
  have ht : T.startAxis.axis ≠ T.endAxis.axis := fun he =>
    hne j.1 (Set.image_injective.mpr (j.2.val : ℍ ≃ᵢ ℍ).injective he)
  rw [translateFamily_eq_lifted_trace S j]
  have h := closed_piece_inter_lifted_seam T hz ht
  ext w
  constructor
  · rintro ⟨hw, hseg⟩
    have hm : w ∈ closure (piece X.val (D.side b) z) ∩ T.line.carrier := h.symm ▸ hseg
    exact ⟨hw, hm.2⟩
  · rintro ⟨hw, hwall⟩
    exact ⟨hw, h ▸ (show w ∈ closure (piece X.val (D.side b) z) ∩ T.line.carrier from
      ⟨subset_closure hw, hwall⟩)⟩

theorem lifted_seam_chamber_eq (S : Fin 3 → SeamLift A b z)
    (hz : X.val.projection z ∈ D.side b) (hne : ∀ i, (S i).startAxis.axis ≠ (S i).endAxis.axis)
    {w : ℍ} (hw : w ∈ liftedCutDomain S) :
    connectedComponentIn (liftedCutDomain S) w =
      sameSides (piece X.val (D.side b) z) (seamWall S) w := by
  have he := liftedCutDomain_eq_removedLines S hz hne
  rw [he]
  exact component_eq_sameSides _ _ (pathPoint_mem_piece A b z hz) (he ▸ hw)

/-- Obtain the disjoint signed seams in the supplied piece, then describe
the open chambers of their actual lifted complement by their sides. -/
theorem exists_signed_seam_chambers (A : Collars D) (b : Bool) (z : ℍ)
    (hz : X.val.projection z ∈ D.side b) :
    ∃ (q : Fin 3 ≃ Adjacent A b) (S : Fin 3 → SeamLift A b z),
      (∀ i, cuffLabel hz (S i).startAxis = q i ∧ cuffLabel hz (S i).endAxis = q (i + 1) ∧
        IsEmbedding (projectedSegment (S i))) ∧
      (Pairwise fun i j => Disjoint (range (projectedSegment (S i))) (range (projectedSegment (S j)))) ∧
      IsOpen (liftedCutDomain S) ∧
      ∀ w ∈ liftedCutDomain S, connectedComponentIn (liftedCutDomain S) w =
        sameSides (piece X.val (D.side b) z) (seamWall S) w := by
  obtain ⟨q, α, hαi, hα₀, hα₁, hα, ha⟩ := exists_proper_reference_arcs A b z hz
  obtain ⟨S, hS, hdis⟩ := exists_three_disjoint_signed_seams A b z hz q α hαi hα₀ hα₁ hα ha
  have hne (i : Fin 3) : (S i).startAxis.axis ≠ (S i).endAxis.axis := by
    apply axes_ne_of_labels_ne hz
    intro he
    exact ReferenceArcAttachment.ne_next i (q.injective ((hS i).1.symm.trans (he.trans (hS i).2.1)))
  exact ⟨q, S, fun i => ⟨(hS i).1, (hS i).2.1, (hS i).2.2.2.1⟩, hdis,
    liftedCutDomain_open S, fun w hw => lifted_seam_chamber_eq S hz hne hw⟩

end Bolza.PaperSkeleton.MetricPants.ActualLiftedSeamChambers
