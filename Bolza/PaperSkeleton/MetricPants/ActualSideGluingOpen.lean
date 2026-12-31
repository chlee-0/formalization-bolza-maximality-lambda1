/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.MetricPants.ActualSideGluingClosed
public import Bolza.PaperSkeleton.MetricPants.CutSideHomeomorph
public import Bolza.ThetaFamily.DoubleDecomposition.SewnSides

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.MetricPants.ActualSideGluingOpen

open Set Topology Model Theta HyperbolicPants.Gluing HyperbolicPants.HexagonFaces
open HyperbolicPolygons.Hexagon HyperbolicPolygons.Coordinates
open MetricPants.ActualCollars MetricPants.CutCollarLift MetricPants.CutPieceCover
open MetricPants.CutArcLift MetricPants.LiftedSides MetricPants.CutSideHomeomorph
open MetricPants.SeamLiftData MetricPants.ProjectedSeamDisjoint MetricPants.SignedCuffWalkArc
open MetricPants.SeamComplementCover MetricPants.SeamChamberOrbits
open MetricPants.ActualHexagons MetricPants.ActualHexagonsFrontier
open MetricPants.ActualHexagonsWalk MetricPants.ActualHexagonsClosure
open MetricPants.LabelledSeamWalk MetricPants.AlternatingSixEdges
open MetricPants.ActualSideGluingEdges MetricPants.ActualSideGluingMotion
open MetricPants.ActualSideGluingCover MetricPants.ActualSideGluingClosed
open MetricPants.ActualSideGluingPair
open ThetaFamily.Double ThetaFamily.DoubleTopology ThetaFamily.DoubleAtlasBall
open ThetaFamily.DoubleDecomposition.PantsInterior ThetaFamily.DoubleDecomposition.SewnSides
open scoped UpperHalfPlane

variable {X : GenusTwo} {l : Lengths} {D : PantsDecomposition X l}
variable {A : Collars D} {b : Bool} {z : ℍ}
variable {hz : X.val.projection z ∈ D.side b}
variable {q : Fin 3 ≃ Adjacent A b} {T : ∀ c : Adjacent A b, InwardLift hz c}
variable {S : Fin 3 → SeamLift A b z} {s t : Fin 3 → ℝ}
variable {side₀ side₁ : Fin 3 → Bool} {w₀ w₁ : ℍ}

theorem cutMap_mem_interior {side : Fin 3 → Bool} {w : ℍ}
    (G : ChamberHexagon (chamber S w) q T S s t side)
    (hst : ∀ i, s i < t i) (hts : ∀ i, t i < s i + 1)
    (he : ∀ i, IsEmbedding (projectedSegment (S i))) (p : Piece G.hexagon) :
    cutMap w G p ∈ cutInterior X.val (piece X.val (D.side b) z) ↔
      p ∈ strictCuffs G.hexagon := by
  constructor
  · intro hp i
    have hle : form (coord p.val) (G.hexagon.line (cuffIndex i)).outward ≤ 0 :=
      mem_iInter.mp p.property (cuffIndex i)
    apply lt_of_le_of_ne hle
    intro hzero
    have hside := (mem_side_iff G.hexagon (cuffIndex i) p.val).mpr ⟨p.property, hzero⟩
    rw [side_range G hst hts he (cuffIndex i)] at hside
    obtain ⟨v, hv⟩ := hside
    have h := edge_cutMap w G hst hts he (cuffIndex i) v p hv.symm
    rw [walkEdge, alternate_cuff] at h
    have hb : cutMap w G p ∈ signedBoundary hz (q i) := by
      rw [h]
      exact cuffWalkArc_mem (T (q i)) (s i) (t i) (side i) v
    exact signedBoundary_outside hz _ hb hp
  · intro hp
    by_contra hn
    obtain ⟨j, v, hv⟩ := not_interior_has_edge w G p hn
    have hnside (i : Fin 3) : p.val ∉ G.hexagon.side (cuffIndex i) :=
      fun h => (hp i).ne (G.hexagon.side_subset_line _ h)
    rcases cuff_or_seam j with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · apply hnside i
      rw [hv]
      exact side_point G hst hts he _ v
    · have h := edge_cutMap w G hst hts he (seamIndex i) v p hv
      rw [walkEdge, alternate_seam] at h
      rcases v.property.1.eq_or_lt with hv0 | hv0
      · have hv' : v = 0 := Subtype.ext hv0.symm
        rw [hv'] at hv
        change p.val = G.cyclic.located.walk.vertex (seamIndex i) at hv
        rw [← congrFun G.vertex_eq (seamIndex i)] at hv
        apply hnside i
        rw [hv]
        exact vertex_mem_side_end G.hexagon (cuffIndex i)
      · rcases v.property.2.lt_or_eq with hv1 | hv1
        · apply hn
          rw [h]
          exact (projects_into_interior_iff X.val _ ((S i).segment v)).mpr
            ((S i).segment_proper v ⟨hv0, hv1⟩)
        · have hv' : v = 1 := Subtype.ext hv1
          rw [hv', G.cyclic.located.path_end, ← congrFun G.vertex_eq (seamIndex i + 1), seamIndex_next] at hv
          apply hnside (i + 1)
          rw [hv]
          exact vertex_mem_side_start G.hexagon (cuffIndex (i + 1))

variable (G₀ : ChamberHexagon (chamber S w₀) q T S s t side₀)
variable (G₁ : ChamberHexagon (chamber S w₁) q T S s t side₁)
variable (m : ℍ ≃ᵢ ℍ) (hm : ∀ j, m (G₁.hexagon.vertex j) = G₀.hexagon.vertex j)

private theorem open_preimage
    (hst : ∀ i, s i < t i) (hts : ∀ i, t i < s i + 1)
    (he : ∀ i, IsEmbedding (projectedSegment (S i)))
    (F : Pants G₀.hexagon ≃ₜ BaseCut D b z)
    (hF₀ : ∀ p, F (left G₀.hexagon p) = cutMap w₀ G₀ p)
    (hF₁ : ∀ p, F (right G₀.hexagon (pieceMotion G₁.hexagon G₀.hexagon m hm p)) = cutMap w₁ G₁ p)
    (x : Pants G₀.hexagon) :
    x ∈ (pantsCuffs G₀.hexagon)ᶜ ↔ F x ∈ cutInterior X.val (piece X.val (D.side b) z) := by
  have hx : x ∈ range (left G₀.hexagon) ∪ range (right G₀.hexagon) := by
    rw [range_left_union_right]
    exact mem_univ x
  rcases hx with ⟨p, rfl⟩ | ⟨p, rfl⟩
  · rw [hF₀ p]
    exact (piece_mem_pantsOpen G₀.hexagon false p).trans (cutMap_mem_interior G₀ hst hts he p).symm
  · obtain ⟨p', rfl⟩ := (pieceMotion G₁.hexagon G₀.hexagon m hm).surjective p
    rw [hF₁ p']
    exact (piece_mem_pantsOpen G₀.hexagon true _).trans (by
      rw [cutMap_mem_interior G₁ hst hts he p']
      change (∀ i, form (coord (m p'.val)) (G₀.hexagon.line (cuffIndex i)).outward < 0) ↔
        (∀ i, form (coord p'.val) (G₁.hexagon.line (cuffIndex i)).outward < 0)
      simp only [score_transport G₁.hexagon G₀.hexagon m hm])

/-- Restrict the labelled closed gluing away from the cuffs. The formulas
specify the homeomorphism on every projected point of each retained piece. -/
theorem restrict_side_gluing
    (hst : ∀ i, s i < t i) (hts : ∀ i, t i < s i + 1)
    (he : ∀ i, IsEmbedding (projectedSegment (S i)))
    (hU : projects D b z (chamber S w₀) ∪ projects D b z (chamber S w₁) = seamComplement S)
    (hI : closure (projects D b z (chamber S w₀)) ∩
      closure (projects D b z (chamber S w₁)) = closedSeams S) :
    ∃ f : D.side b ≃ₜ sewnSide G₀.hexagon 0 false,
      (∀ p (hp : cutMap w₀ G₀ p ∈ cutInterior X.val (piece X.val (D.side b) z)),
        (f (sideHomeomorph X.val hz (D.openSide b) (D.connectedSide b)
          ⟨cutMap w₀ G₀ p, hp⟩)).val = incl G₀.hexagon 0 false (left G₀.hexagon p)) ∧
      (∀ p (hp : cutMap w₁ G₁ p ∈ cutInterior X.val (piece X.val (D.side b) z)),
        (f (sideHomeomorph X.val hz (D.openSide b) (D.connectedSide b)
          ⟨cutMap w₁ G₁ p, hp⟩)).val =
          incl G₀.hexagon 0 false (right G₀.hexagon (pieceMotion G₁.hexagon G₀.hexagon m hm p))) := by
  obtain ⟨F, hF₀, hF₁⟩ := closed_gluing G₀ G₁ m hm hst hts he hU hI
  let e := F.subtype (open_preimage G₀ G₁ m hm hst hts he F hF₀ hF₁)
  let J := (incl_closedEmbedding G₀.hexagon 0 false).isEmbedding.homeomorphImage
    (pantsCuffs G₀.hexagon)ᶜ
  let V := sideHomeomorph X.val hz (D.openSide b) (D.connectedSide b)
  refine ⟨V.symm.trans (e.symm.trans J), ?_, ?_⟩
  · intro p hp
    have hf : F.symm (cutMap w₀ G₀ p) = left G₀.hexagon p := by
      rw [← hF₀ p, F.symm_apply_apply]
    change incl G₀.hexagon 0 false
      (F.symm (V.symm (V ⟨cutMap w₀ G₀ p, hp⟩)).val) = _
    rw [V.symm_apply_apply, hf]
  · intro p hp
    have hf : F.symm (cutMap w₁ G₁ p) =
        right G₀.hexagon (pieceMotion G₁.hexagon G₀.hexagon m hm p) := by
      rw [← hF₁ p, F.symm_apply_apply]
    change incl G₀.hexagon 0 false
      (F.symm (V.symm (V ⟨cutMap w₁ G₁ p, hp⟩)).val) = _
    rw [V.symm_apply_apply, hf]

end Bolza.PaperSkeleton.MetricPants.ActualSideGluingOpen
