/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.MetricPants.ActualSideGluingAlign
public import Bolza.PaperSkeleton.MetricPants.ActualSideGluingPair
import all Bolza.HyperbolicPants.PantsDescent

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.MetricPants.ActualSideGluingClosed

open Set Topology Model Theta HyperbolicPants.Gluing HyperbolicPants.PantsDescent
open MetricPants.ActualCollars MetricPants.CutCollarLift MetricPants.CutPieceCover
open MetricPants.CutArcLift MetricPants.LiftedSides MetricPants.SeamComplementCover
open MetricPants.SeamLiftData MetricPants.ProjectedSeamDisjoint MetricPants.SeamChamberOrbits
open MetricPants.ActualHexagons MetricPants.ActualHexagonsFrontier MetricPants.ActualHexagonsClosure
open MetricPants.LabelledSeamWalk MetricPants.AlternatingSixEdges
open MetricPants.ActualSideGluingEdges MetricPants.ActualSideGluingMotion
open MetricPants.ActualSideGluingAlign MetricPants.ActualSideGluingCover
open MetricPants.ActualSideGluingPair
open scoped UpperHalfPlane

variable {X : GenusTwo} {l : Lengths} {D : PantsDecomposition X l}
variable {A : Collars D} {b : Bool} {z : ℍ}
variable {hz : X.val.projection z ∈ D.side b}
variable {q : Fin 3 ≃ Adjacent A b} {T : ∀ c : Adjacent A b, InwardLift hz c}
variable {S : Fin 3 → SeamLift A b z} {s t : Fin 3 → ℝ}
variable {side₀ side₁ : Fin 3 → Bool} {w₀ w₁ : ℍ}
variable (G₀ : ChamberHexagon (chamber S w₀) q T S s t side₀)
variable (G₁ : ChamberHexagon (chamber S w₁) q T S s t side₁)
variable (m : ℍ ≃ᵢ ℍ) (hm : ∀ j, m (G₁.hexagon.vertex j) = G₀.hexagon.vertex j)

def markedPoint {side : Fin 3 → Bool} {w : ℍ}
    (G : ChamberHexagon (chamber S w) q T S s t side)
    (hst : ∀ i, s i < t i) (hts : ∀ i, t i < s i + 1)
    (he : ∀ i, IsEmbedding (projectedSegment (S i))) (i : Fin 3) (v : unitInterval) :
    Piece G.hexagon :=
  ⟨G.cyclic.located.walk.path (seamIndex i) v,
    side_subset_region _ _ (side_point G hst hts he _ v)⟩

theorem marked_project {side : Fin 3 → Bool} {w : ℍ}
    (G : ChamberHexagon (chamber S w) q T S s t side)
    (hst : ∀ i, s i < t i) (hts : ∀ i, t i < s i + 1)
    (he : ∀ i, IsEmbedding (projectedSegment (S i))) (i : Fin 3) (v : unitInterval) :
    cutMap w G (markedPoint G hst hts he i v) = projectedSegment (S i) v := by
  simpa only [walkEdge, alternate_seam] using
    edge_cutMap w G hst hts he (seamIndex i) v (markedPoint G hst hts he i v) rfl

theorem marked_motion
    (hst : ∀ i, s i < t i) (hts : ∀ i, t i < s i + 1)
    (he : ∀ i, IsEmbedding (projectedSegment (S i))) (i : Fin 3) (v : unitInterval) :
    pieceMotion G₁.hexagon G₀.hexagon m hm (markedPoint G₁ hst hts he i v) =
      markedPoint G₀ hst hts he i v := by
  apply Subtype.ext
  change m (G₁.cyclic.located.walk.path (seamIndex i) v) =
    G₀.cyclic.located.walk.path (seamIndex i) v
  rw [seam_motion_agrees G₀ G₁ m hm i (side_point G₁ hst hts he _ v)]
  exact seam_path_align G₀ G₁ i v

theorem cross_projection
    (hst : ∀ i, s i < t i) (hts : ∀ i, t i < s i + 1)
    (he : ∀ i, IsEmbedding (projectedSegment (S i)))
    (hI : closure (projects D b z (chamber S w₀)) ∩
      closure (projects D b z (chamber S w₁)) = closedSeams S)
    (p : Piece G₀.hexagon) (p' : Piece G₁.hexagon) :
    cutMap w₀ G₀ p = cutMap w₁ G₁ p' ↔
      p = pieceMotion G₁.hexagon G₀.hexagon m hm p' ∧ p ∈ seamSet G₀.hexagon := by
  constructor
  · intro h
    have hp : cutMap w₀ G₀ p ∈ closedSeams S := by
      rw [← hI, ← range_cutMap w₀ G₀, ← range_cutMap w₁ G₁, h]
      exact ⟨⟨p, h⟩, mem_range_self p'⟩
    obtain ⟨i, v, hv⟩ := mem_iUnion.mp hp
    have h₀ := cutMap_injective w₀ G₀ ((marked_project G₀ hst hts he i v).trans hv)
    have h₁ := cutMap_injective w₁ G₁ ((marked_project G₁ hst hts he i v).trans (hv.trans h))
    refine ⟨h₀.symm.trans ((marked_motion G₀ G₁ m hm hst hts he i v).symm.trans
      (congrArg (pieceMotion G₁.hexagon G₀.hexagon m hm) h₁)), ?_⟩
    rw [← h₀]
    change (G₀.cyclic.located.walk.path (seamIndex i) v) ∈ seams G₀.hexagon
    exact mem_iUnion.mpr ⟨i, side_point G₀ hst hts he _ v⟩
  · rintro ⟨hp, hs⟩
    change p.val ∈ seams G₀.hexagon at hs
    obtain ⟨i, hi⟩ := mem_iUnion.mp hs
    have hpath : p.val ∈ range (G₀.cyclic.located.walk.path (seamIndex i)) := by
      rw [← side_range G₀ hst hts he (seamIndex i)]
      exact hi
    obtain ⟨v, hv⟩ := hpath
    have h₀ : markedPoint G₀ hst hts he i v = p := Subtype.ext hv
    have h₁ : markedPoint G₁ hst hts he i v = p' :=
      (pieceMotion G₁.hexagon G₀.hexagon m hm).injective
        ((marked_motion G₀ G₁ m hm hst hts he i v).trans (h₀.trans hp))
    rw [← h₀, ← h₁, marked_project, marked_project]

theorem ranges_cover_cut
    (hU : projects D b z (chamber S w₀) ∪ projects D b z (chamber S w₁) = seamComplement S)
    (hI : closure (projects D b z (chamber S w₀)) ∩
      closure (projects D b z (chamber S w₁)) = closedSeams S) :
    range (cutMap w₀ G₀) ∪ range (cutMap w₁ G₁) = univ := by
  rw [range_cutMap, range_cutMap]
  apply eq_univ_of_forall
  intro x
  apply closure_minimal _ (isClosed_closure.union isClosed_closure) (cutInterior_dense D b z x)
  intro y hy
  by_cases hs : y ∈ closedSeams S
  · exact Or.inl ((show y ∈ closure (projects D b z (chamber S w₀)) ∩
        closure (projects D b z (chamber S w₁)) from hI.symm ▸ hs).1)
  · have h : y ∈ seamComplement S := ⟨hy, hs⟩
    rw [← hU] at h
    exact h.elim (fun hy => Or.inl (subset_closure hy)) (fun hy => Or.inr (subset_closure hy))

/-- The inverse of the closed labelled gluing, obtained from the two
injective projected pieces and their exact seam overlap. -/
theorem closed_gluing
    (hst : ∀ i, s i < t i) (hts : ∀ i, t i < s i + 1)
    (he : ∀ i, IsEmbedding (projectedSegment (S i)))
    (hU : projects D b z (chamber S w₀) ∪ projects D b z (chamber S w₁) = seamComplement S)
    (hI : closure (projects D b z (chamber S w₀)) ∩
      closure (projects D b z (chamber S w₁)) = closedSeams S) :
    ∃ F : Pants G₀.hexagon ≃ₜ BaseCut D b z,
      (∀ p, F (left G₀.hexagon p) = cutMap w₀ G₀ p) ∧
      (∀ p, F (right G₀.hexagon (pieceMotion G₁.hexagon G₀.hexagon m hm p)) = cutMap w₁ G₁ p) := by
  letI cutHausdorff : T2Space (BaseCut D b z) := cutPiece_t2 X.val _
  let e := pieceMotion G₁.hexagon G₀.hexagon m hm
  let f := cutMap w₀ G₀
  let g : Piece G₀.hexagon → BaseCut D b z := cutMap w₁ G₁ ∘ e.symm
  have hc (p q : Piece G₀.hexagon) : f p = g q ↔ p = q ∧ p ∈ seamSet G₀.hexagon := by
    have hp := cross_projection G₀ G₁ m hm hst hts he hI p (e.symm q)
    change f p = g q ↔ p = e (e.symm q) ∧ p ∈ seamSet G₀.hexagon at hp
    rwa [e.apply_symm_apply] at hp
  have hrg : range g = range (cutMap w₁ G₁) := by
    change range (cutMap w₁ G₁ ∘ (e.symm : Piece G₀.hexagon → Piece G₁.hexagon)) =
      range (cutMap w₁ G₁)
    rw [range_comp, e.symm.surjective.range_eq, image_univ]
  have hcov : range f ∪ range g = univ := by
    rw [hrg]
    exact ranges_cover_cut G₀ G₁ hU hI
  let F := homeomorph_of_pieces G₀.hexagon f g (cutMap_continuous w₀ G₀)
    ((cutMap_continuous w₁ G₁).comp e.symm.continuous)
    (cutMap_injective w₀ G₀) ((cutMap_injective w₁ G₁).comp e.symm.injective) hc hcov
  refine ⟨F, fun p => ?_, fun p => ?_⟩
  · unfold F homeomorph_of_pieces
    rfl
  · unfold F homeomorph_of_pieces
    change g (e p) = cutMap w₁ G₁ p
    exact congrArg (cutMap w₁ G₁) (e.symm_apply_apply p)

end Bolza.PaperSkeleton.MetricPants.ActualSideGluingClosed
