/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.MetricPants.ActualHexagonsFrontier

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.MetricPants.ActualHexagonsIncidence

open Set Topology Model Theta HyperbolicPants.Gluing HyperbolicPolygons.Lines
open HyperbolicPolygons.Coordinates
open MetricPants.ActualCollars MetricPants.CutCollarLift MetricPants.CutPieceCover MetricPants.CutArcLift
open MetricPants.SeamLiftData MetricPants.SeamLiftTranslate MetricPants.ProjectedSeamDisjoint
open MetricPants.ActualLiftedSeamChambers MetricPants.LabelledSeamWalk MetricPants.AlternatingSixEdges
open MetricPants.LiftedSupports MetricPants.LorentzLineMotion MetricPants.NativeSeamChambers
open MetricPants.ActualHexagonsFrontier MetricPants.ActualHexagonsWalk MetricPants.ActualHexagonsClosure
open MetricPants.SeamChamberOrbits MetricPants.SeamComplementCover MetricPants.LiftedSides
open scoped UpperHalfPlane

variable {X : GenusTwo} {l : Lengths} {D : PantsDecomposition X l}
variable {A : Collars D} {b : Bool} {z : ℍ}
variable {hz : X.val.projection z ∈ D.side b}
variable {Ω : Set ℍ} {q : Fin 3 ≃ Adjacent A b} {T : ∀ c : Adjacent A b, InwardLift hz c}
variable {S : Fin 3 → SeamLift A b z} {s t : Fin 3 → ℝ} {side : Fin 3 → Bool}

private theorem translated_start_label (B : ChamberFrontier Ω q T S s t side)
    (hStart : ∀ i, cuffLabel hz (S i).startAxis = q i) (i : Fin 3) :
    cuffLabel hz (B.seam i).startAxis = q i :=
  (cuffLabel_translateAxis hz (S i).startAxis (B.seamDeck i)).trans (hStart i)

private theorem translated_end_label (B : ChamberFrontier Ω q T S s t side)
    (hEnd : ∀ i, cuffLabel hz (S i).endAxis = q (i + 1)) (i : Fin 3) :
    cuffLabel hz (B.seam i).endAxis = q (i + 1) :=
  (cuffLabel_translateAxis hz (S i).endAxis (B.seamDeck i)).trans (hEnd i)

private theorem cuff_axis_join (B : ChamberFrontier Ω q T S s t side) (i : Fin 3) :
    (B.seam (i + 1)).startLine.carrier = (B.seam i).endLine.carrier := by
  rw [(B.seam (i + 1)).start_carrier, (B.seam i).end_carrier]
  apply axes_eq_of_common_point (p := B.walk.vertex (cuffIndex (i + 1)))
  · exact B.cuff_path_axis (i + 1) 0
  · rw [← seamIndex_next, ← B.path_end]
    change (B.walk.edge (seamIndex i) 1).val ∈ _
    rw [B.seam_eq]
    exact (B.seam i).segment_end

theorem perpendicular (B : ChamberFrontier Ω q T S s t side) (j : Fin 6) :
    (B.line j).Perpendicular (B.line (j + 1)) := by
  rcases cuff_or_seam j with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · change (B.line (cuffIndex i)).Perpendicular (B.line (seamIndex i))
    simp only [ChamberFrontier.line, alternate_cuff, alternate_seam]
    exact (form_comm _ _).trans (B.seam i).start_perp
  · rw [seamIndex_next]
    simp only [ChamberFrontier.line, alternate_cuff, alternate_seam]
    exact perpendicular_of_same_carrier _ _ _ (cuff_axis_join B i) (B.seam i).end_perp

private theorem vertex_seam_membership (B : ChamberFrontier Ω q T S s t side) (j : Fin 6) :
    ∃ i, (j = seamIndex i ∨ j = seamIndex i + 1) ∧
      project D b z (B.walk.edge j 0) ∈ range (projectedSegment (S i)) := by
  rcases cuff_or_seam j with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · refine ⟨i - 1, Or.inr ?_, ?_⟩
    · rw [seamIndex_next, sub_add_cancel]
    · rw [B.walk.start_projects]
      simpa only [walkVertex, alternate_cuff, incoming] using
        (mem_range_self (f := projectedSegment (S (i - 1))) (1 : unitInterval))
  · refine ⟨i, Or.inl rfl, ?_⟩
    rw [B.walk.start_projects]
    simpa only [walkVertex, alternate_seam, outgoing] using
      (mem_range_self (f := projectedSegment (S i)) (0 : unitInterval))

private theorem vertex_on_seam_projects (B : ChamberFrontier Ω q T S s t side)
    (hStart : ∀ i, cuffLabel hz (S i).startAxis = q i)
    (hEnd : ∀ i, cuffLabel hz (S i).endAxis = q (i + 1))
    (i j : Fin 6) (a : Fin 3) (hi : i = seamIndex a)
    (h : B.walk.vertex j ∈ (B.line i).carrier) :
    project D b z (B.walk.edge j 0) ∈ range (projectedSegment (S a)) := by
  subst i
  have hne : (B.seam a).startAxis.axis ≠ (B.seam a).endAxis.axis := by
    apply axes_ne_of_labels_ne hz
    rw [translated_start_label B hStart, translated_end_label B hEnd]
    exact fun he => ReferenceArcAttachment.ne_next a (q.injective he)
  have hp : B.walk.vertex j ∈ ClosedPiece D b z ∩ (B.seam a).line.carrier :=
    ⟨(B.walk.edge j 0).property, by simpa only [ChamberFrontier.line, alternate_seam] using h⟩
  rw [closed_piece_inter_lifted_seam (B.seam a) hz hne] at hp
  obtain ⟨v, hv⟩ := hp
  have he : (B.seam a).segment v = B.walk.edge j 0 := Subtype.ext hv
  refine ⟨v, ?_⟩
  calc
    projectedSegment (S a) v = project D b z ((B.seam a).segment v) :=
      (cutProject_moveClosed X.val _ (B.seamDeck a) ((S a).segment v)).symm
    _ = _ := congrArg (project D b z) he

private theorem vertex_on_cuff_index (B : ChamberFrontier Ω q T S s t side)
    (hStart : ∀ i, cuffLabel hz (S i).startAxis = q i)
    (hEnd : ∀ i, cuffLabel hz (S i).endAxis = q (i + 1))
    (i j : Fin 6) (a : Fin 3) (hi : i = cuffIndex a)
    (h : B.walk.vertex j ∈ (B.line i).carrier) :
    j = cuffIndex a ∨ j = seamIndex a := by
  subst i
  have hmem : project D b z (B.walk.edge j 0) ∈ signedBoundary hz (q a) :=
    (projects_into_signed_boundary_iff hz (q a) _).mpr ⟨(B.seam a).startAxis,
      translated_start_label B hStart a, by
        change B.walk.vertex j ∈ (B.seam a).startAxis.axis
        simpa only [ChamberFrontier.line, alternate_cuff, (B.seam a).start_carrier] using h⟩
  rw [B.walk.start_projects] at hmem
  have same (c : Fin 3) {p : BaseCut D b z} (h₁ : p ∈ signedBoundary hz (q c))
      (h₂ : p ∈ signedBoundary hz (q a)) : c = a := by
    by_contra hn
    exact disjoint_left.mp (signedBoundary_disjoint hz (fun he => hn (q.injective he))) h₁ h₂
  rcases cuff_or_seam j with ⟨c, rfl⟩ | ⟨c, rfl⟩
  · simp only [walkVertex, alternate_cuff] at hmem
    exact Or.inl (congrArg cuffIndex (same c (incoming_signed q S hEnd c) hmem))
  · simp only [walkVertex, alternate_seam] at hmem
    exact Or.inr (congrArg seamIndex (same c (outgoing_signed q S hStart c) hmem))

theorem other_off (B : ChamberFrontier Ω q T S s t side)
    (hStart : ∀ i, cuffLabel hz (S i).startAxis = q i)
    (hEnd : ∀ i, cuffLabel hz (S i).endAxis = q (i + 1))
    (hd : Pairwise (fun i j => Disjoint (range (projectedSegment (S i)))
      (range (projectedSegment (S j))))) (i j : Fin 6) (hji : j ≠ i) (hnext : j ≠ i + 1) :
    B.walk.vertex j ∉ (B.line i).carrier := by
  intro h
  rcases cuff_or_seam i with ⟨a, ha⟩ | ⟨a, ha⟩
  · rcases vertex_on_cuff_index B hStart hEnd i j a ha h with hj | hj
    · exact hji (hj.trans ha.symm)
    · exact hnext (hj.trans (congrArg (fun k : Fin 6 => k + 1) ha.symm))
  · obtain ⟨c, hc, hproj⟩ := vertex_seam_membership B j
    have hac : a = c := by
      by_contra hn
      exact disjoint_left.mp (hd hn) (vertex_on_seam_projects B hStart hEnd i j a ha h) hproj
    subst c
    exact hc.elim (fun hj => hji (hj.trans ha.symm))
      (fun hj => hnext (hj.trans (congrArg (fun k : Fin 6 => k + 1) ha.symm)))

theorem avoids (S : Fin 3 → SeamLift A b z) (u : ClosedPiece D b z)
    (hu : u.val ∈ liftedCutDomain S)
    (B : ChamberFrontier (chamber S u.val) q T S s t side)
    (hStart : ∀ i, cuffLabel hz (S i).startAxis = q i)
    (hEnd : ∀ i, cuffLabel hz (S i).endAxis = q (i + 1))
    (i : Fin 6) {w : ℍ} (hw : w ∈ chamber S u.val) : w ∉ (B.line i).carrier := by
  have hne (a : Fin 3) : (S a).startAxis.axis ≠ (S a).endAxis.axis := by
    apply axes_ne_of_labels_ne hz
    rw [hStart, hEnd]
    exact fun he => ReferenceArcAttachment.ne_next a (q.injective he)
  have hwSide : w ∈ sameSides (piece X.val (D.side b) z) (seamWall S) u.val := by
    rw [← lifted_seam_chamber_eq S hz hne hu]
    exact hw
  rcases cuff_or_seam i with ⟨a, rfl⟩ | ⟨a, rfl⟩
  · rw [ChamberFrontier.line, alternate_cuff, (B.seam a).start_carrier]
    intro haxis
    have hfront := (B.seam a).startAxis.incident haxis
    exact hfront.2 ((piece_open (D.openSide b)).interior_eq.symm ▸ hwSide.1)
  · rw [ChamberFrontier.line, alternate_seam]
    intro hline
    exact (sameSides_subset _ _ _ hwSide).2 (mem_iUnion.mpr ⟨(a, B.seamDeck a), hline⟩)

end Bolza.PaperSkeleton.MetricPants.ActualHexagonsIncidence
