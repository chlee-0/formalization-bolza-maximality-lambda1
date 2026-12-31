/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutTopologyActiveFaces
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutTopologyFrontierSpokeSupport

open Set Topology Model Geodesics
open CutTopologyCuffAxes CutTopologyDirichletCuffs CutTopologyDirichletChambers CutTopologyDirichletLines
open CutTopologyPolygonBoundary CutTopologyActiveFaces CutTopologyFiniteBoundary
open ThinPartNativeDirichlet ThinPartNativeHalfspaces ThinPartCellRadial ThinPartCellSides
open ThinPartBisectorMeasure ThinPartFanMeasure ThinPartFanTriangles
open HyperbolicPolygons.Lines HyperbolicPolygons.Hexagon
open MetricPants.LiftedSupports (orientedScore orientedScore_zero orientedScore_affine)
open ThinPartFermi (Plane)
open scoped UpperHalfPlane

variable {X : Surface} {c : Fin 3 → SimpleGeodesic X} {A : CuffAxes c} {x : ℍ}

private theorem affine_zero_on_spoke_of_contact (f : Plane → ℝ)
    (hf : ∀ p q t, f ((1 - t) • p + t • q) = (1 - t) * f p + t * f q)
    {u v w : ℍ} (hu : 0 ≤ f (coordinates u)) (hv : 0 ≤ f (coordinates v))
    (hw : coordinates w ∈ openSegment ℝ (coordinates u) (coordinates v))
    (hzero : f (coordinates w) = 0) :
    ∀ q ∈ spoke u v, f (coordinates q) = 0 := by
  rw [openSegment_eq_image] at hw
  obtain ⟨t, ht, he⟩ := hw
  have hsum : (1 - t) * f (coordinates u) + t * f (coordinates v) = 0 := by
    rw [← hf (coordinates u) (coordinates v) t]
    exact (congrArg f he).trans hzero
  have ht₀ : 0 < t := ht.1
  have ht₁ : 0 < 1 - t := sub_pos.mpr ht.2
  have hu' : f (coordinates u) = 0 := by
    by_contra h
    exact (add_pos_of_pos_of_nonneg (mul_pos ht₁ (lt_of_le_of_ne hu (Ne.symm h)))
      (mul_nonneg ht₀.le hv)).ne' hsum
  have hv' : f (coordinates v) = 0 := by
    by_contra h
    exact (add_pos_of_nonneg_of_pos (mul_nonneg ht₁.le hu)
      (mul_pos ht₀ (lt_of_le_of_ne hv (Ne.symm h)))).ne' hsum
  rintro q ⟨s, _, _, hq⟩
  rw [hq, hf, hu', hv', mul_zero, mul_zero, add_zero]

private theorem base_score_ne_zero {z : ℍ} (hz : z ∈ cellWithoutCuffs c x) (p : CellWall A x) :
    affineScore (wall p) (coordinates z) ≠ 0 := by
  intro h
  rw [cellWithoutCuffs_eq A x] at hz
  exact hz.2 (mem_iUnion.mpr ⟨p, (carrier_iff_equation (wall p) z).mpr h⟩)

private theorem mem_region_of_frontier {z : ℍ} {y : Plane} (hy : y ∈ frontier (weakRegion A x z)) :
    y ∈ weakRegion A x z := (weakRegion_closed A x z).closure_eq ▸ frontier_subset_closure hy

/-- A frontier spoke meeting a cuff in its relative interior lies
entirely on that lifted cuff, including its endpoints. -/
theorem frontier_spoke_subset_cuff_of_open_contact {z u v w : ℍ} (hz : z ∈ cellWithoutCuffs c x)
    (hs : ∀ q ∈ spoke u v, coordinates q ∈ frontier (weakRegion A x z))
    (hw : coordinates w ∈ openSegment ℝ (coordinates u) (coordinates v))
    (p : CellWall A x) (hwall : w ∈ (wall p).carrier) :
    spoke u v ⊆ (wall p).carrier := by
  have hu := mem_region_of_frontier (hs u ((spoke_mem_iff _ _ _).mpr (left_mem_segment ℝ _ _)))
  have hv := mem_region_of_frontier (hs v ((spoke_mem_iff _ _ _).mpr (right_mem_segment ℝ _ _)))
  have hzero := affine_zero_on_spoke_of_contact (orientedScore z (wall p)) (orientedScore_affine z (wall p))
    (mem_iInter.mp hu.2 p) (mem_iInter.mp hv.2 p) hw (orientedScore_zero z (wall p) hwall)
  intro q hq
  have hprod : affineScore (wall p) (coordinates z) * affineScore (wall p) (coordinates q) = 0 := hzero q hq
  exact (carrier_iff_equation (wall p) q).mpr ((mul_eq_zero.mp hprod).resolve_left (base_score_ne_zero hz p))

/-- A frontier point away from the cuffs belongs to the original
Dirichlet frontier. -/
theorem mem_cell_frontier_of_region_frontier {z w : ℍ} (hz : z ∈ cellWithoutCuffs c x)
    (hw : coordinates w ∈ frontier (weakRegion A x z))
    (haway : w ∉ ⋃ p : CellWall A x, (wall p).carrier) :
    w ∈ frontier (cell X.group x) := by
  letI compactQuotient : CompactSpace (ThinPartEmbeddedCollar.Ambient X.group) :=
    X.quotient.symm.compactSpace
  letI finiteWalls : Finite (CellWall A x) := (dirichlet_meetingCuffs_finite A x).to_subtype
  have hc (p : CellWall A x) : Continuous (orientedScore z (wall p)) := by
    have hs : Continuous (affineScore (wall p)) :=
      ((continuous_const.mul continuous_fst).add (continuous_const.mul continuous_snd)).sub continuous_const
    exact continuous_const.mul hs
  rcases frontier_subset_active (coordinateCell_compact X.group x).isClosed
      (fun p : CellWall A x => orientedScore z (wall p)) hc hw with ⟨_, hF⟩ | h
  · exact (coordinates_mem_frontier X.group x w).mp hF
  · obtain ⟨p, _, hp⟩ := mem_iUnion.mp h
    have hprod : affineScore (wall p) (coordinates z) * affineScore (wall p) (coordinates w) = 0 := hp
    exact (haway (mem_iUnion.mpr ⟨p,
      (carrier_iff_equation (wall p) w).mpr ((mul_eq_zero.mp hprod).resolve_left
        (base_score_ne_zero hz p))⟩)).elim

/-- A frontier spoke with a relative interior point away from the cuffs
lies on an actual genuine Dirichlet side. -/
theorem exists_genuine_side_of_open_contact {z u v w : ℍ} (hz : z ∈ cellWithoutCuffs c x)
    (hne : u ≠ v) (hs : ∀ q ∈ spoke u v, coordinates q ∈ frontier (weakRegion A x z))
    (hw : coordinates w ∈ openSegment ℝ (coordinates u) (coordinates v))
    (haway : w ∉ ⋃ p : CellWall A x, (wall p).carrier) :
    ∃ g : sides X.group x, spoke u v ⊆ cellOverlap X.group x g.val := by
  letI compactQuotient : CompactSpace (ThinPartEmbeddedCollar.Ambient X.group) :=
    X.quotient.symm.compactSpace
  have hSp : w ∈ spoke u v := (spoke_mem_iff _ _ _).mpr (openSegment_subset_segment ℝ _ _ hw)
  have hwF := mem_cell_frontier_of_region_frontier hz (hs w hSp) haway
  obtain ⟨g, hg, hwE⟩ := (frontier_iff_overlap X.group X.disjoint x w).mp hwF
  rw [cellOverlap_eq] at hwE
  let y := (g : ℍ ≃ᵢ ℍ) x
  have hcell (q : ℍ) (hq : q ∈ spoke u v) : q ∈ cell X.group x :=
    (coordinates_mem_cell X.group x q).mp (mem_region_of_frontier (hs q hq)).1
  have hn (q : ℍ) (hq : q ∈ spoke u v) : 0 ≤ -cut x y (coordinates q) :=
    neg_nonneg.mpr ((distance_le_iff_cut q x y).mp ((hcell q hq) g))
  have ha (p q : Plane) (t : ℝ) :
      -cut x y ((1 - t) • p + t • q) = (1 - t) * (-cut x y p) + t * (-cut x y q) := by
    rw [cut_segment]
    ring
  have hzero := affine_zero_on_spoke_of_contact (fun p => -cut x y p) ha
    (hn u ((spoke_mem_iff _ _ _).mpr (left_mem_segment ℝ _ _)))
    (hn v ((spoke_mem_iff _ _ _).mpr (right_mem_segment ℝ _ _))) hw
    (neg_eq_zero.mpr ((distance_eq_iff_cut w x y).mp hwE.2))
  have hsub : spoke u v ⊆ cellOverlap X.group x g := by
    intro q hq
    rw [cellOverlap_eq]
    exact ⟨hcell q hq, (distance_eq_iff_cut q x y).mpr (neg_eq_zero.mp (hzero q hq))⟩
  exact ⟨⟨g, hg, u, v, hsub ((spoke_mem_iff _ _ _).mpr (left_mem_segment ℝ _ _)),
    hsub ((spoke_mem_iff _ _ _).mpr (right_mem_segment ℝ _ _)), hne⟩, hsub⟩

end Bolza.PaperSkeleton.BersDraft.CutTopologyFrontierSpokeSupport
