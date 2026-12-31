/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutTopologyNativeFanCover
import Bolza.PaperSkeleton.BersDraft.CutTopologyConvexRadial

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutTopologyFanIncidence

open Set Topology Model Geodesics
open CutTopologyCuffAxes CutTopologyPolygonBoundary CutTopologyActiveFaces CutTopologyConvexRadial
open ThinPartNativeHalfspaces ThinPartFanMeasure ThinPartFanTriangles
open scoped UpperHalfPlane

variable {X : Surface} {c : Fin 3 → SimpleGeodesic X} {A : CuffAxes c} {x : ℍ}

private theorem center_mem_triangle (z a b : ℍ) : z ∈ triangle z a b :=
  (triangle_nested z a b z).mp ⟨a, (spoke_mem_iff _ _ _).mpr (left_mem_segment ℝ _ _),
    (spoke_mem_iff _ _ _).mpr (left_mem_segment ℝ _ _)⟩

private theorem eq_frontierPoint_of_spokes {z y p q : ℍ}
    (hz : coordinates z ∈ interior (weakRegion A x z)) (hy : y ≠ z)
    (hp : coordinates p ∈ frontier (weakRegion A x z))
    (hq : coordinates q ∈ frontier (weakRegion A x z))
    (h₁ : y ∈ spoke z p) (h₂ : y ∈ spoke z q) : p = q := by
  obtain ⟨s, hs, _, he⟩ := h₁
  obtain ⟨t, ht, _, he'⟩ := h₂
  have htpos (r : ℍ) (u : ℝ) (hu : 0 ≤ u)
      (he : coordinates y = (1 - u) • coordinates z + u • coordinates r) : 0 < u := by
    have hne : u ≠ 0 := by
      intro h
      apply hy
      apply coordinates_injective
      simpa [h] using he
    exact lt_of_le_of_ne hu (Ne.symm hne)
  exact coordinates_injective ((radial_frontier_unique (weakRegion_convex A x z) hz hp hq
    (htpos p s hs he) (htpos q t ht he') he he').1)

/-- Two native triangles in one fan meet at the center and on the spokes
to their common boundary points. -/
theorem triangle_inter_eq_spokes_of_base_inter {z a b d e : ℍ}
    (hz : coordinates z ∈ interior (weakRegion A x z))
    (h₁ : ∀ p ∈ spoke a b, coordinates p ∈ frontier (weakRegion A x z))
    (h₂ : ∀ p ∈ spoke d e, coordinates p ∈ frontier (weakRegion A x z)) :
    triangle z a b ∩ triangle z d e = {z} ∪ ⋃ w : (spoke a b ∩ spoke d e : Set ℍ), spoke z w.val := by
  ext y
  constructor
  · rintro ⟨hy₁, hy₂⟩
    by_cases h : y = z
    · exact Or.inl (mem_singleton_iff.mpr h)
    · obtain ⟨p, hp, hsp⟩ := (triangle_nested z a b y).mpr hy₁
      obtain ⟨q, hq, hsq⟩ := (triangle_nested z d e y).mpr hy₂
      have he := eq_frontierPoint_of_spokes hz h (h₁ p hp) (h₂ q hq) hsp hsq
      exact Or.inr (mem_iUnion.mpr ⟨⟨p, hp, he.symm ▸ hq⟩, hsp⟩)
  · rintro (hy | hy)
    · rw [mem_singleton_iff] at hy
      subst y
      exact ⟨center_mem_triangle z a b, center_mem_triangle z d e⟩
    · obtain ⟨w, hw⟩ := mem_iUnion.mp hy
      exact ⟨(triangle_nested z a b y).mp ⟨w.val, w.property.1, hw⟩,
        (triangle_nested z d e y).mp ⟨w.val, w.property.2, hw⟩⟩

private theorem eq_endpoint_of_marked_base {W : Set ℍ} {a b p : ℍ}
    (hgap : Disjoint (coordinates '' W) (openSegment ℝ (coordinates a) (coordinates b)))
    (hp : p ∈ W) (hs : p ∈ spoke a b) : p = a ∨ p = b := by
  by_contra! hn
  have h₁ := coordinates_injective.ne (Ne.symm hn.1)
  have h₂ := coordinates_injective.ne (Ne.symm hn.2)
  exact Set.disjoint_left.mp hgap (mem_image_of_mem coordinates hp)
    (mem_openSegment_of_ne_left_right h₁ h₂ ((spoke_mem_iff _ _ _).mp hs))

/-- The intersection of two distinct marked fan triangles consists of the
center and spokes to shared endpoints of their bases. -/
theorem triangle_inter_eq_spokes_of_shared_endpoints {z a b d e : ℍ} {W : Set ℍ}
    (hz : coordinates z ∈ interior (weakRegion A x z))
    (h₁ : ∀ p ∈ spoke a b, coordinates p ∈ frontier (weakRegion A x z))
    (h₂ : ∀ p ∈ spoke d e, coordinates p ∈ frontier (weakRegion A x z))
    (hgap₁ : Disjoint (coordinates '' W) (openSegment ℝ (coordinates a) (coordinates b)))
    (hgap₂ : Disjoint (coordinates '' W) (openSegment ℝ (coordinates d) (coordinates e)))
    (hW : spoke a b ∩ spoke d e ⊆ W) :
    triangle z a b ∩ triangle z d e =
      {z} ∪ ⋃ w : (({a, b} : Set ℍ) ∩ {d, e} : Set ℍ), spoke z w.val := by
  have hbase : spoke a b ∩ spoke d e = ({a, b} : Set ℍ) ∩ {d, e} := by
    ext p
    constructor
    · rintro ⟨hp, hq⟩
      have hw := hW ⟨hp, hq⟩
      simpa only [mem_inter_iff, mem_insert_iff, mem_singleton_iff] using
        And.intro (eq_endpoint_of_marked_base hgap₁ hw hp) (eq_endpoint_of_marked_base hgap₂ hw hq)
    · simp only [mem_inter_iff, mem_insert_iff, mem_singleton_iff]
      intro h
      constructor
      · rcases h.1 with rfl | rfl
        · exact (spoke_mem_iff _ _ _).mpr (left_mem_segment ℝ _ _)
        · exact (spoke_mem_iff _ _ _).mpr (right_mem_segment ℝ _ _)
      · rcases h.2 with rfl | rfl
        · exact (spoke_mem_iff _ _ _).mpr (left_mem_segment ℝ _ _)
        · exact (spoke_mem_iff _ _ _).mpr (right_mem_segment ℝ _ _)
  rw [triangle_inter_eq_spokes_of_base_inter hz h₁ h₂, hbase]

end Bolza.PaperSkeleton.BersDraft.CutTopologyFanIncidence
