/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.TorusTwoHoledCutClippedTriangles
public import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsNativeSubtriangle
import Bolza.ThinPartQuotientNullity
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.TorusTwoHoledCutClippedRefinement

open Set Metric Topology PaperSkeleton.Model PaperSkeleton.Geodesics
open PaperSkeleton.BersDraft
open CutTopologyTriangleProjection CutMeshEqualityPantsNativeRefinement
open CutMeshEqualityPantsNativeBranchCover CutMeshEqualityPantsNativeSubtriangle
open ThinPartNativeDirichlet ThinPartNativeHalfspaces ThinPartTriangleSquare
open ThinPartEmbeddedCollar ThinPartQuotientNullity
open TorusTwoHoledCutMarkedClipping TorusTwoHoledCutClippedTriangles
open scoped UpperHalfPlane

variable {X : Surface} {n : ℕ} {c : Fin n → SimpleGeodesic X} {o : ℍ}

/-- The checked affine diameter control for native midpoint subdivision
uses only the compact cell and the parent regions inside it. -/
theorem exists_cell_refinement_depth {δ : ℝ} (hδ : 0 < δ) :
    ∃ d : ℕ, ∀ (T U : NativeTriangle), T.region ⊆ cell X.group o →
      U ∈ T.descendants d →
      dist (coordinates U.y) (coordinates U.x) < δ ∧
        dist (coordinates U.z) (coordinates U.x) < δ := by
  letI compactQuotient : CompactSpace (Ambient X.group) := X.quotient.symm.compactSpace
  have hK := cell_compact X.group o
  obtain ⟨r, hr, hnear⟩ := Metric.uniformContinuousOn_iff.mp
    (hK.uniformContinuousOn_of_continuous coordinates_continuous.continuousOn) δ hδ
  obtain ⟨a, ha⟩ := Metric.isBounded_iff.mp hK.isBounded
  let L := max a 1
  have hL : 0 < L := zero_lt_one.trans_le (le_max_right _ _)
  obtain ⟨d, hd⟩ := exists_pow_lt_of_lt_one (div_pos hr hL) (by norm_num : (1 / 2 : ℝ) < 1)
  have hs : L * (1 / 2 : ℝ) ^ d < r := by
    rw [mul_comm]
    exact (lt_div_iff₀ hL).mp hd
  refine ⟨d, fun T U hT hU => ?_⟩
  have hbound : T.sidesBounded L :=
    ⟨(ha (hT T.vertices_mem.1) (hT T.vertices_mem.2.1)).trans (le_max_left _ _),
     (ha (hT T.vertices_mem.2.1) (hT T.vertices_mem.2.2)).trans (le_max_left _ _),
     (ha (hT T.vertices_mem.2.2) (hT T.vertices_mem.1)).trans (le_max_left _ _)⟩
  have hsub := (NativeTriangle.descendant_region_subset hU).trans hT
  obtain ⟨h₀, _, h₂⟩ := NativeTriangle.descendant_sides hbound hU
  have hx := hsub U.vertices_mem.1
  have hy := hsub U.vertices_mem.2.1
  have hz := hsub U.vertices_mem.2.2
  exact ⟨hnear U.y hy U.x hx (by rw [dist_comm U.y U.x]; exact h₀.trans_lt hs),
    hnear U.z hz U.x hx (h₂.trans_lt hs)⟩

abbrev RefinedFace (P : MarkedClipping c o) (d : ℕ) :=
  Σ q : Face P, (nativeTriangle P q).descendants d

theorem refinedFace_finite (P : MarkedClipping c o) (d : ℕ) : Finite (RefinedFace P d) := by
  letI finiteFaces : Finite (Face P) := face_finite P
  letI finiteLeaves : ∀ q : Face P, Finite ((nativeTriangle P q).descendants d) :=
    fun q => (NativeTriangle.descendants_finite d _).to_subtype
  infer_instance

theorem refined_triangles_cover_cell (P : MarkedClipping c o) (d : ℕ) :
    (⋃ q : RefinedFace P d, q.2.val.region) = cell X.group o := by
  rw [← triangles_cover_cell P]
  ext u
  constructor
  · rintro hu
    obtain ⟨⟨q, U⟩, hU⟩ := mem_iUnion.mp hu
    exact mem_iUnion.mpr ⟨q, NativeTriangle.descendant_region_subset U.property hU⟩
  · rintro hu
    obtain ⟨q, hq⟩ := mem_iUnion.mp hu
    rw [← NativeTriangle.descendants_cover d (nativeTriangle P q)] at hq
    obtain ⟨U, hU⟩ := mem_iUnion.mp hq
    exact mem_iUnion.mpr ⟨⟨q, U⟩, hU⟩

/-- A common depth puts every leaf of the actual clipped fan in an
injective native chart. This step uses the same leaves on matched slots. -/
theorem exists_clipped_patches (P : MarkedClipping c o) :
    ∃ (d : ℕ) (patch : RefinedFace P d → TrianglePatch X), ∀ q,
      (patch q).x = q.2.val.x ∧ (patch q).p = q.2.val.y ∧ (patch q).q = q.2.val.z := by
  letI compactQuotient : CompactSpace (Ambient X.group) := X.quotient.symm.compactSpace
  obtain ⟨δ, hδ, hbranch⟩ := exists_native_branch_radius X (cell_compact X.group o)
  obtain ⟨d, hdepth⟩ := exists_cell_refinement_depth (X := X) (o := o) hδ
  have hp (q : RefinedFace P d) :
      ∃ T : TrianglePatch X, T.x = q.2.val.x ∧ T.p = q.2.val.y ∧ T.q = q.2.val.z := by
    have hT : (nativeTriangle P q.1).region ⊆ cell X.group o := by
      rw [← triangles_cover_cell P]
      exact subset_iUnion (fun q => (nativeTriangle P q).region) q.1
    have hx := hT (NativeTriangle.descendant_region_subset q.2.property q.2.val.vertices_mem.1)
    obtain ⟨z, hz⟩ := hbranch q.2.val.x hx
    obtain ⟨hy, hw⟩ := hdepth _ _ hT q.2.property
    have hsub := triangle_subset_coordinate_preimage (convex_ball (coordinates q.2.val.x) δ)
      (mem_ball_self hδ) (mem_ball.mpr hy) (mem_ball.mpr hw)
    have hdet := NativeTriangle.descendant_det_ne (triangle_nondegenerate P q.1) q.2.property
    exact ⟨⟨z, q.2.val.x, q.2.val.y, q.2.val.z, hdet, hsub.trans hz⟩, rfl, rfl, rfl⟩
  exact ⟨d, fun q => (hp q).choose, fun q => (hp q).choose_spec⟩

theorem clipped_patches_cover (P : MarkedClipping c o) (d : ℕ)
    (patch : RefinedFace P d → TrianglePatch X)
    (hpatch : ∀ q, (patch q).x = q.2.val.x ∧ (patch q).p = q.2.val.y ∧
      (patch q).q = q.2.val.z) :
    (⋃ q, (patch q).face) = univ := by
  refine eq_univ_iff_forall.mpr fun x => ?_
  obtain ⟨u, hu, he⟩ := cell_projects_surjective X.group X.disjoint o (X.quotient.symm x)
  have hproj : X.projection u = x := (X.projection_eq u).symm.trans
    ((congrArg X.quotient he).trans (X.quotient.apply_symm_apply x))
  rw [← refined_triangles_cover_cell P d] at hu
  obtain ⟨q, hq⟩ := mem_iUnion.mp hu
  refine mem_iUnion.mpr ⟨q, ?_⟩
  rw [TrianglePatch.face, (hpatch q).1, (hpatch q).2.1, (hpatch q).2.2]
  exact ⟨u, hq, hproj⟩

end Bolza.TorusTwoHoledCutClippedRefinement
