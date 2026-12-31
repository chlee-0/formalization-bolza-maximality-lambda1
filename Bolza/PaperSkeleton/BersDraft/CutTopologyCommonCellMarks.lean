/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutTopologyCellRegions
public import Bolza.PaperSkeleton.BersDraft.CutTopologySideEndpointMarks
import Bolza.PaperSkeleton.BersDraft.CutTopologyClippedPolygon
import Bolza.PaperSkeleton.BersDraft.CutTopologyMarkSaturation

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutTopologyCommonCellMarks

open Set Topology Model Geodesics
open CutTopologyCuffAxes CutTopologySideEndpointMarks CutTopologyCellRegions
open CutTopologyMarkSaturation CutTopologyClippedPolygon CutTopologyActiveFaces
open ThinPartNativeDirichlet ThinPartNativeHalfspaces ThinPartCellRadial
open ThinPartCellSides ThinPartBisectorMeasure
open ThinPartFermi (Plane)
open scoped UpperHalfPlane

variable {X : Surface} {c : Fin 3 → SimpleGeodesic X} {A : CuffAxes c} {x : ℍ}

private theorem frontier_region_subset_cell (R : regions A x) :
    frontier R.val ⊆ coordinateCell X.group x := by
  obtain ⟨z, hz⟩ := R.property
  rw [← hz]
  intro y hy
  have h : y ∈ CutTopologyPolygonBoundary.weakRegion A x z.val :=
    (weakRegion_closed A x z.val).closure_eq ▸ frontier_subset_closure hy
  exact h.1

private theorem cover_endpoints_subset_frontier {K V : Set Plane} {B : Set (Plane × Plane)}
    (hc : frontier K = V ∪ ⋃ b : B, segment ℝ b.val.1 b.val.2) :
    V ∪ (Prod.fst '' B ∪ Prod.snd '' B) ⊆ frontier K := by
  rw [hc]
  intro y hy
  rcases hy with hy | (hy | hy)
  · exact Or.inl hy
  · obtain ⟨b, hb, rfl⟩ := hy
    exact Or.inr (mem_iUnion.mpr ⟨⟨b, hb⟩, left_mem_segment ℝ _ _⟩)
  · obtain ⟨b, hb, rfl⟩ := hy
    exact Or.inr (mem_iUnion.mpr ⟨⟨b, hb⟩, right_mem_segment ℝ _ _⟩)

/-- One finite set of cell marks contains all side marks and the vertices
of a clipped frontier cover of every realized polygon. It is invariant
under all side pairings on the closed overlaps. -/
theorem exists_common_cell_marks (M : SideEndpointMarks A x) :
    ∃ W : Set ℍ, W.Finite ∧ W ⊆ cell X.group x ∧
      (∀ g : sides X.group x, M.marks g.val ⊆ W) ∧
      (∀ g : X.group, (g : ℍ ≃ᵢ ℍ).symm '' (W ∩ cellOverlap X.group x g) =
        W ∩ cellOverlap X.group x g⁻¹) ∧
      ∀ R : regions A x, ∃ (V : Set Plane) (B : Set (Plane × Plane)), B.Finite ∧
        frontier R.val = V ∪ (⋃ b : B, segment ℝ b.val.1 b.val.2) ∧
        V ∪ (Prod.fst '' B ∪ Prod.snd '' B) ⊆ coordinates '' W := by
  classical
  letI compactQuotient : CompactSpace (ThinPartEmbeddedCollar.Ambient X.group) :=
    X.quotient.symm.compactSpace
  letI finiteRegions : Finite (regions A x) := (regions_finite A x).to_subtype
  letI finiteSides : Finite (sides X.group x) := (sides_finite X.group X.disjoint x).to_subtype
  have hex (R : regions A x) :
      ∃ (V : Set Plane) (B : Set (Plane × Plane)), V.Finite ∧ B.Finite ∧
        frontier R.val = V ∪ (⋃ b : B, segment ℝ b.val.1 b.val.2) := by
    obtain ⟨z, hz⟩ := R.property
    rw [← hz]
    exact weakRegion_finite_clipped_boundary M z.property.1
  choose V B hV hB hcov using hex
  let F (R : regions A x) := V R ∪ (Prod.fst '' B R ∪ Prod.snd '' B R)
  let S₀ := coordinates ⁻¹' (⋃ R, F R)
  let S₁ := ⋃ g : sides X.group x, M.marks g.val
  let W := saturatedMarks X x (S₀ ∪ S₁)
  have hF (R : regions A x) : (F R).Finite :=
    (hV R).union (((hB R).image Prod.fst).union ((hB R).image Prod.snd))
  have hfin₀ : S₀.Finite := (Set.finite_iUnion hF).preimage coordinates_injective.injOn
  have hfin₁ : S₁.Finite := Set.finite_iUnion fun g => M.finite g.val
  have hS₀ : S₀ ⊆ cell X.group x := by
    intro w hw
    obtain ⟨R, hR⟩ := mem_iUnion.mp hw
    exact (coordinates_mem_cell X.group x w).mp
      (frontier_region_subset_cell R (cover_endpoints_subset_frontier (hcov R) hR))
  have hS₁ : S₁ ⊆ cell X.group x := by
    intro w hw
    obtain ⟨g, hg⟩ := mem_iUnion.mp hw
    have hw' := M.subset g.val hg
    rw [cellOverlap_eq] at hw'
    exact hw'.1
  have hs : S₀ ∪ S₁ ⊆ W := subset_saturatedMarks X x (union_subset hS₀ hS₁)
  refine ⟨W, saturatedMarks_finite X x (hfin₀.union hfin₁), inter_subset_left, ?_,
    saturatedMarks_overlap_paired X x (S₀ ∪ S₁), ?_⟩
  · intro g w hw
    exact hs (Or.inr (mem_iUnion.mpr ⟨g, hw⟩))
  · intro R
    refine ⟨V R, B R, hB R, hcov R, ?_⟩
    intro q hq
    have hqCell := frontier_region_subset_cell R (cover_endpoints_subset_frontier (hcov R) hq)
    obtain ⟨w, _, rfl⟩ := hqCell
    have hw : w ∈ S₀ := mem_iUnion.mpr ⟨R, hq⟩
    exact mem_image_of_mem coordinates (hs (Or.inl hw))

end Bolza.PaperSkeleton.BersDraft.CutTopologyCommonCellMarks
