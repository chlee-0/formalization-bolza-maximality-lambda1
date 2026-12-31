/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutTopologyPolygonBoundary
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FunProp

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutTopologyActiveFaces

open Set Metric Topology Model Geodesics
open CutTopologyCuffAxes CutTopologyDirichletLines CutTopologyDirichletChambers
open CutTopologySideEndpointMarks CutTopologySideSubdivision CutTopologyPolygonBoundary
open ThinPartNativeHalfspaces ThinPartNativeDirichlet ThinPartCellRadial ThinPartBisectorIntersections
open ThinPartCellSides ThinPartFanTriangles
open MetricPants.LiftedSupports (orientedScore orientedScore_affine orientedScore_zero)
open HyperbolicPolygons.Lines HyperbolicPolygons.Hexagon
open ThinPartFermi (Plane)
open scoped UpperHalfPlane

variable {X : Surface} {c : Fin 3 → SimpleGeodesic X} {A : CuffAxes c} {x : ℍ}

theorem weakRegion_closed (A : CuffAxes c) (x z : ℍ) : IsClosed (weakRegion A x z) := by
  letI compactQuotient : CompactSpace (ThinPartEmbeddedCollar.Ambient X.group) :=
    X.quotient.symm.compactSpace
  have h (p : CellWall A x) : Continuous (orientedScore z (wall p)) := by
    have hscore : Continuous (affineScore (wall p)) :=
      ((continuous_const.mul continuous_fst).add (continuous_const.mul continuous_snd)).sub continuous_const
    exact continuous_const.mul hscore
  exact (coordinateCell_compact X.group x).isClosed.inter
    (isClosed_iInter fun p => isClosed_le continuous_const (h p))

theorem weakRegion_convex (A : CuffAxes c) (x z : ℍ) : Convex ℝ (weakRegion A x z) := by
  refine (cell_image_convex X.group x).inter (convex_iInter fun p => ?_)
  intro u hu v hv a b ha hb hab
  change 0 ≤ orientedScore z (wall p) (a • u + b • v)
  have he := orientedScore_affine z (wall p) u v b
  change orientedScore z (wall p) ((1 - b) • u + b • v) =
    (1 - b) * orientedScore z (wall p) u + b * orientedScore z (wall p) v at he
  rw [show 1 - b = a by linarith] at he
  rw [he]
  exact add_nonneg (mul_nonneg ha hu) (mul_nonneg hb hv)

/-- Each clipped original boundary segment is still a boundary subset. -/
private theorem base_frontier_mem {z : ℍ} {y : Plane}
    (hy : y ∈ weakRegion A x z) (hK : y ∈ frontier (coordinateCell X.group x)) :
    y ∈ frontier (weakRegion A x z) :=
  ⟨subset_closure hy, fun hi => hK.2 (interior_mono inter_subset_left hi)⟩

private theorem orientedScore_basepoint_pos {z : ℍ} (hz : z ∈ cellWithoutCuffs c x)
    (p : CellWall A x) : 0 < orientedScore z (wall p) (coordinates z) := by
  have hne : affineScore (wall p) (coordinates z) ≠ 0 := by
    intro h
    have hz' := hz
    rw [cellWithoutCuffs_eq A x] at hz'
    exact hz'.2 (mem_iUnion.mpr ⟨p, (carrier_iff_equation (wall p) z).mpr h⟩)
  exact mul_self_pos.mpr hne

/-- An active cuff score cannot vanish at an interior point. Interpolate
away from the basepoint to find a point violating that score. -/
private theorem active_wall_mem_frontier {z : ℍ} (hz : z ∈ cellWithoutCuffs c x)
    {y : Plane} (hy : y ∈ weakRegion A x z) (p : CellWall A x)
    (hzero : orientedScore z (wall p) y = 0) : y ∈ frontier (weakRegion A x z) := by
  refine ⟨subset_closure hy, ?_⟩
  intro hint
  let f (t : ℝ) : Plane := (1 - t) • y + t • coordinates z
  have hf : Continuous f := by
    unfold f
    fun_prop
  let U := f ⁻¹' interior (weakRegion A x z)
  have hU : IsOpen U := isOpen_interior.preimage hf
  have h0 : (0 : ℝ) ∈ U := by
    change f 0 ∈ interior (weakRegion A x z)
    simpa [f] using hint
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU 0 h0
  let t := -(r / 2)
  have ht : t < 0 := neg_lt_zero.mpr (half_pos hr)
  have hmem : t ∈ Metric.ball (0 : ℝ) r := by
    change dist t 0 < r
    rw [Real.dist_eq, sub_zero, abs_of_neg ht]
    dsimp [t]
    linarith
  have hPt : f t ∈ weakRegion A x z := interior_subset (hball hmem)
  have hscore : 0 ≤ orientedScore z (wall p) (f t) := mem_iInter.mp hPt.2 p
  have he := orientedScore_affine z (wall p) y (coordinates z) t
  change orientedScore z (wall p) (f t) =
    (1 - t) * orientedScore z (wall p) y + t * orientedScore z (wall p) (coordinates z) at he
  rw [he, hzero, mul_zero, zero_add] at hscore
  exact (not_le_of_gt (mul_neg_of_neg_of_pos ht (orientedScore_basepoint_pos hz p))) hscore

/-- Each cuff face clipped by the sign region lies in its frontier. -/
theorem cuff_face_subset_frontier {z : ℍ} (hz : z ∈ cellWithoutCuffs c x)
    (p : CellWall A x) :
    weakRegion A x z ∩ coordinates '' (cell X.group x ∩ (wall p).carrier) ⊆
      frontier (weakRegion A x z) := by
  rintro _ ⟨hy, w, ⟨_, hp⟩, rfl⟩
  exact active_wall_mem_frontier hz hy p (orientedScore_zero z (wall p) hp)

/-- The clipped face cover is exact. It retains zero-length clipped
segments and the original junctions. -/
theorem weakRegion_frontier_eq (M : SideEndpointMarks A x) {z : ℍ}
    (hz : z ∈ cellWithoutCuffs c x) :
    frontier (weakRegion A x z) =
      ((weakRegion A x z ∩ coordinates '' junctions X.group x) ∪
        (⋃ g : sides X.group x, ⋃ p : sideIntervals M g.val,
          weakRegion A x z ∩ segment ℝ (coordinates p.val.1) (coordinates p.val.2))) ∪
      ⋃ p : CellWall A x, weakRegion A x z ∩ coordinates '' (cell X.group x ∩ (wall p).carrier) := by
  letI compactQuotient : CompactSpace (ThinPartEmbeddedCollar.Ambient X.group) :=
    X.quotient.symm.compactSpace
  refine Set.Subset.antisymm (weakRegion_frontier_subset M hz) ?_
  apply union_subset
  · apply union_subset
    · rintro _ ⟨hy, u, hu, rfl⟩
      apply base_frontier_mem hy ((coordinates_mem_frontier X.group x u).mpr ?_)
      rw [cell_frontier_eq_marked M]
      exact Or.inl hu
    · apply iUnion_subset
      intro g
      apply iUnion_subset
      intro p y hy
      obtain ⟨u, hu, rfl⟩ :=
        (show y ∈ coordinates '' ThinPartFanMeasure.spoke p.val.1 p.val.2 by
          rw [coordinates_spoke]
          exact hy.2)
      apply base_frontier_mem hy.1 ((coordinates_mem_frontier X.group x u).mpr ?_)
      rw [cell_frontier_eq_marked M]
      exact Or.inr (mem_iUnion.mpr ⟨g, mem_iUnion.mpr ⟨p, hu⟩⟩)
  · exact iUnion_subset (cuff_face_subset_frontier hz)

end Bolza.PaperSkeleton.BersDraft.CutTopologyActiveFaces
