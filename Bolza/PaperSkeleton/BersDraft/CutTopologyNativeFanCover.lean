/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutTopologyActiveFaces
import Bolza.PaperSkeleton.BersDraft.CutTopologyConvexRadial

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutTopologyNativeFanCover

open Set Topology Model Geodesics
open CutTopologyCuffAxes CutTopologyPolygonBoundary CutTopologyActiveFaces CutTopologyConvexRadial
open ThinPartNativeHalfspaces ThinPartNativeDirichlet ThinPartCellRadial
open ThinPartFanTriangles ThinPartFanMeasure
open scoped UpperHalfPlane

variable {X : Surface} {c : Fin 3 → SimpleGeodesic X} {A : CuffAxes c} {x : ℍ}

/-- A weak sign region is a closed subset of the compact Dirichlet cell. -/
theorem weakRegion_compact (A : CuffAxes c) (x z : ℍ) : IsCompact (weakRegion A x z) := by
  letI compactQuotient : CompactSpace (ThinPartEmbeddedCollar.Ambient X.group) :=
    X.quotient.symm.compactSpace
  exact (coordinateCell_compact X.group x).of_isClosed_subset (weakRegion_closed A x z) inter_subset_left

/-- The coordinate ray from the chamber center lifts to an actual native
spoke ending at a point of the chamber frontier. -/
theorem exists_native_frontier_spoke {z q : ℍ} (hz : coordinates z ∈ interior (weakRegion A x z))
    (hq : coordinates q ∈ weakRegion A x z) (hn : q ≠ z) :
    ∃ p : ℍ, coordinates p ∈ frontier (weakRegion A x z) ∧ q ∈ spoke z p := by
  obtain ⟨p, hp, t, ht, ht₁, he⟩ :=
    exists_radial_frontier (weakRegion_compact A x z) (weakRegion_convex A x z) hz hq
      (coordinates_injective.ne hn)
  have hpK : p ∈ weakRegion A x z :=
    (weakRegion_closed A x z).closure_eq ▸ frontier_subset_closure hp
  have hpCell : p ∈ coordinates '' cell X.group x := hpK.1
  obtain ⟨w, _, rfl⟩ := hpCell
  refine ⟨w, hp, (spoke_mem_iff _ _ _).mpr ?_⟩
  rw [segment_eq_image]
  exact ⟨t, ⟨ht.le, ht₁⟩, he.symm⟩

/-- Boundary segments give native fan triangles. Any vertices supplied
separately in the frontier cover give spokes to those vertices. -/
theorem mem_native_fan_of_frontier_cover {ι : Type*} {z q : ℍ}
    (hz : coordinates z ∈ interior (weakRegion A x z)) (hq : coordinates q ∈ weakRegion A x z)
    (V : Set ℍ) (a b : ι → ℍ)
    (hcov : frontier (weakRegion A x z) =
      coordinates '' V ∪ ⋃ i, segment ℝ (coordinates (a i)) (coordinates (b i))) :
    q = z ∨ (∃ p ∈ V, q ∈ spoke z p) ∨ ∃ i, q ∈ triangle z (a i) (b i) := by
  by_cases hn : q = z
  · exact Or.inl hn
  · right
    obtain ⟨p, hp, hsp⟩ := exists_native_frontier_spoke hz hq hn
    rw [hcov] at hp
    rcases hp with hp | hp
    · obtain ⟨v, hv, he⟩ := hp
      exact Or.inl ⟨v, hv, (coordinates_injective he).symm ▸ hsp⟩
    · obtain ⟨i, hi⟩ := mem_iUnion.mp hp
      exact Or.inr ⟨i, (triangle_nested z (a i) (b i) q).mp
        ⟨p, (spoke_mem_iff _ _ _).mpr hi, hsp⟩⟩

end Bolza.PaperSkeleton.BersDraft.CutTopologyNativeFanCover
