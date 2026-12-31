/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutTopologyNativeFanCover
import Bolza.PaperSkeleton.BersDraft.CutTopologyFrontierEdgesCover
import Mathlib.Topology.Algebra.ContinuousAffineMap

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutTopologyTriangleFanCoverage

open Set Topology Model Geodesics
open CutTopologyCuffAxes CutTopologyPolygonBoundary CutTopologyActiveFaces CutTopologyNativeFanCover
open CutTopologyFrontierEdgesCover
open ThinPartNativeHalfspaces ThinPartFanTriangles
open scoped UpperHalfPlane

variable {X : Surface} {c : Fin 3 → SimpleGeodesic X} {A : CuffAxes c} {x : ℍ}

/-- A finite frontier presentation of a full-dimensional sign region is
covered by its segments alone. -/
theorem weakRegion_frontier_eq_fan_bases {ι : Type*} [Finite ι] {z : ℍ}
    (hz : coordinates z ∈ interior (weakRegion A x z)) {V : Set ℍ} (hV : V.Finite)
    (a b : ι → ℍ)
    (hcov : frontier (weakRegion A x z) =
      coordinates '' V ∪ ⋃ i, segment ℝ (coordinates (a i)) (coordinates (b i))) :
    frontier (weakRegion A x z) = ⋃ i, segment ℝ (coordinates (a i)) (coordinates (b i)) := by
  obtain ⟨hpre, hne⟩ := frontier_preconnected_not_subsingleton (weakRegion_compact A x z)
    (weakRegion_convex A x z) ⟨coordinates z, hz⟩
  have hc : IsClosed (⋃ i, segment ℝ (coordinates (a i)) (coordinates (b i))) := by
    apply isClosed_iUnion_of_finite
    intro i
    rw [segment_eq_image_lineMap]
    have hcont : Continuous (AffineMap.lineMap (coordinates (a i)) (coordinates (b i)) : ℝ → _) :=
      (ContinuousAffineMap.lineMap (R := ℝ) (coordinates (a i)) (coordinates (b i))).continuous
    exact (isCompact_Icc.image hcont).isClosed
  exact eq_of_closed_cover_with_finite_points hpre hne hc (hV.image coordinates) hcov

/-- A nonempty finite collection of bases covering the frontier gives
a triangle-only cover of the native sign region. -/
theorem weakRegion_eq_native_triangles {ι : Type*} [Nonempty ι] {z : ℍ}
    (hz : coordinates z ∈ interior (weakRegion A x z)) (a b : ι → ℍ)
    (hcov : frontier (weakRegion A x z) = ⋃ i, segment ℝ (coordinates (a i)) (coordinates (b i))) :
    coordinates ⁻¹' weakRegion A x z = ⋃ i, triangle z (a i) (b i) := by
  apply Set.Subset.antisymm
  · intro q hq
    have hcov' : frontier (weakRegion A x z) =
        coordinates '' (∅ : Set ℍ) ∪ ⋃ i, segment ℝ (coordinates (a i)) (coordinates (b i)) := by
      simpa only [image_empty, empty_union] using hcov
    rcases mem_native_fan_of_frontier_cover hz hq ∅ a b hcov' with h | h | h
    · subst q
      obtain ⟨i⟩ := ‹Nonempty ι›
      refine mem_iUnion.mpr ⟨i, (triangle_nested _ _ _ _).mp ⟨a i, ?_, ?_⟩⟩
      · exact (spoke_mem_iff _ _ _).mpr (left_mem_segment ℝ _ _)
      · exact (spoke_mem_iff _ _ _).mpr (left_mem_segment ℝ _ _)
    · obtain ⟨_, hm, _⟩ := h
      exact (show False from hm).elim
    · exact mem_iUnion.mpr h
  · intro q hq
    obtain ⟨i, ht⟩ := mem_iUnion.mp hq
    obtain ⟨w, hw, hq'⟩ := (triangle_nested _ _ _ _).mpr ht
    have hwSeg := (spoke_mem_iff _ _ _).mp hw
    have hwF : coordinates w ∈ frontier (weakRegion A x z) :=
      hcov.symm ▸ mem_iUnion.mpr ⟨i, hwSeg⟩
    have hwP : coordinates w ∈ weakRegion A x z :=
      (weakRegion_closed A x z).closure_eq ▸ frontier_subset_closure hwF
    exact (weakRegion_convex A x z).segment_subset (interior_subset hz) hwP
      ((spoke_mem_iff _ _ _).mp hq')

end Bolza.PaperSkeleton.BersDraft.CutTopologyTriangleFanCoverage
