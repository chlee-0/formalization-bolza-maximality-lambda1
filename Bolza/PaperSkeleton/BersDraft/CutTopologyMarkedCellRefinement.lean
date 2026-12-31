/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutTopologyCommonCellMarks
import Bolza.PaperSkeleton.BersDraft.CutTopologyFrontierEdgesCover
import Bolza.PaperSkeleton.BersDraft.CutTopologyRefineSegments
import Bolza.PaperSkeleton.BersDraft.CutTopologyNativeFanCover
import Mathlib.Topology.Algebra.ContinuousAffineMap

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutTopologyMarkedCellRefinement

open Set Topology Model Geodesics
open CutTopologyCuffAxes CutTopologyCellRegions CutTopologySideEndpointMarks CutTopologyCommonCellMarks
open CutTopologyFrontierEdgesCover CutTopologyRefineSegments CutTopologyNativeFanCover CutTopologyActiveFaces
open ThinPartNativeDirichlet ThinPartNativeHalfspaces ThinPartBisectorMeasure
open ThinPartFermi (Plane)
open scoped UpperHalfPlane

/-- The directed endpoint pairs of a frontier subdivision prescribed by
a global set of marks. The underlying edges are the closed segment sets. -/
def markedSegments (W K : Set Plane) : Set (Plane × Plane) :=
  {e | e.1 ∈ W ∧ e.2 ∈ W ∧ e.1 ≠ e.2 ∧ segment ℝ e.1 e.2 ⊆ frontier K ∧
    Disjoint W (openSegment ℝ e.1 e.2)}

theorem markedSegments_finite {W : Set Plane} (hW : W.Finite) (K : Set Plane) :
    (markedSegments W K).Finite :=
  (hW.prod hW).subset fun _ he => ⟨he.1, he.2.1⟩

private theorem closed_segment_union {B : Set (Plane × Plane)} (hB : B.Finite) :
    IsClosed (⋃ e : B, segment ℝ e.val.1 e.val.2) := by
  letI finitePairs : Finite B := hB.to_subtype
  apply isClosed_iUnion_of_finite
  intro e
  rw [segment_eq_image_lineMap]
  have hcont : Continuous (AffineMap.lineMap e.val.1 e.val.2 : ℝ → Plane) :=
    (ContinuousAffineMap.lineMap (R := ℝ) e.val.1 e.val.2).continuous
  exact (isCompact_Icc.image hcont).isClosed

/-- A frontier cover with marked endpoints refines into the full set of
nondegenerate marked frontier segments. -/
theorem frontier_eq_markedSegments {W K V : Set Plane} {B : Set (Plane × Plane)}
    (hW : W.Finite) (hK : IsCompact K) (hv : Convex ℝ K) (hi : (interior K).Nonempty)
    (hmarks : V ∪ (Prod.fst '' B ∪ Prod.snd '' B) ⊆ W)
    (hcov : frontier K = V ∪ ⋃ e : B, segment ℝ e.val.1 e.val.2) :
    frontier K = ⋃ e : markedSegments W K, segment ℝ e.val.1 e.val.2 := by
  obtain ⟨hpre, hne⟩ := frontier_preconnected_not_subsingleton hK hv hi
  apply eq_of_closed_cover_with_finite_points hpre hne (closed_segment_union (markedSegments_finite hW K))
    (hW.subset (inter_subset_left : W ∩ frontier K ⊆ W))
  apply Set.Subset.antisymm ?_ (union_subset inter_subset_right (iUnion_subset fun e => e.property.2.2.2.1))
  intro y hy
  have hy' : y ∈ V ∪ ⋃ e : B, segment ℝ e.val.1 e.val.2 := hcov ▸ hy
  rcases hy' with hyV | hyB
  · exact Or.inl ⟨hmarks (Or.inl hyV), hy⟩
  · obtain ⟨e, he⟩ := mem_iUnion.mp hyB
    have h₁ := hmarks (Or.inr (Or.inl (mem_image_of_mem Prod.fst e.property)))
    have h₂ := hmarks (Or.inr (Or.inr (mem_image_of_mem Prod.snd e.property)))
    by_cases h : e.val.1 = e.val.2
    · rw [← h, segment_same, mem_singleton_iff] at he
      exact Or.inl ⟨he.symm ▸ h₁, hy⟩
    · obtain ⟨p, hp, q, hq, hn, hmem, hsub, hd⟩ := exists_bracket_in_segment W hW h₁ h₂ h he
      have hF : segment ℝ p q ⊆ frontier K := by
        rw [hcov]
        exact fun _ hs => Or.inr (mem_iUnion.mpr ⟨e, hsub hs⟩)
      exact Or.inr (mem_iUnion.mpr ⟨⟨(p, q), hp, hq, hn, hF, hd⟩, hmem⟩)

/-- The restriction to a common boundary trace is determined entirely
by the shared marks and the trace itself. -/
theorem markedSegments_eq_on_common_trace {W K L T : Set Plane}
    (hK : T ⊆ frontier K) (hL : T ⊆ frontier L) :
    markedSegments W K ∩ {e | segment ℝ e.1 e.2 ⊆ T} =
      markedSegments W L ∩ {e | segment ℝ e.1 e.2 ⊆ T} := by
  apply Set.Subset.antisymm
  · rintro e ⟨⟨ha, hb, hn, _, hgap⟩, he⟩
    exact ⟨⟨ha, hb, hn, he.trans hL, hgap⟩, he⟩
  · rintro e ⟨⟨ha, hb, hn, _, hgap⟩, he⟩
    exact ⟨⟨ha, hb, hn, he.trans hK, hgap⟩, he⟩

variable {X : Surface} {c : Fin 3 → SimpleGeodesic X} {A : CuffAxes c} {x : ℍ}

/-- Simultaneous finite marked refinement of all realized sign regions in
one cell. The common vertex set is already closed under the side pairing. -/
theorem exists_common_marked_refinement (M : SideEndpointMarks A x) :
    ∃ W : Set ℍ, W.Finite ∧ W ⊆ cell X.group x ∧
      (∀ g : X.group, (g : ℍ ≃ᵢ ℍ).symm '' (W ∩ cellOverlap X.group x g) =
        W ∩ cellOverlap X.group x g⁻¹) ∧
      ∀ R : regions A x,
        frontier R.val = ⋃ e : markedSegments (coordinates '' W) R.val, segment ℝ e.val.1 e.val.2 := by
  obtain ⟨W, hW, hcell, _, hpair, hcover⟩ := exists_common_cell_marks M
  refine ⟨W, hW, hcell, hpair, ?_⟩
  intro R
  obtain ⟨V, B, _, hcov, hmarks⟩ := hcover R
  obtain ⟨z, hz⟩ := R.property
  have hK : IsCompact R.val := hz ▸ weakRegion_compact A x z.val
  have hv : Convex ℝ R.val := hz ▸ weakRegion_convex A x z.val
  have hi : (interior R.val).Nonempty := hz ▸ ⟨coordinates z.val, z.property.2⟩
  exact frontier_eq_markedSegments (hW.image coordinates) hK hv hi hmarks hcov

end Bolza.PaperSkeleton.BersDraft.CutTopologyMarkedCellRefinement
