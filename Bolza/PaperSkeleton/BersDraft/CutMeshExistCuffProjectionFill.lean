/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutMeshExistCuffBaseGeometry
public import Bolza.PaperSkeleton.BersDraft.CutMeshExistCuffFacePatch
import Bolza.PaperSkeleton.MetricPants.LiftedSides

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshExistCuffProjectionFill

open Set Filter Topology Metric Model Geodesics
open ClosedGeodesicsLoops
open CutMeshBaseDeckOverlap CutMeshClosedFan CutMeshFanBases CutMeshPolygonMarks CutMeshTriangleBoundary
open CutMeshExistCuffBaseGeometry CutMeshExistCuffFacePatch CutMeshExistSignedNeighborhood
open CutMeshExistSlotHalves CutMeshExistSlotHeight
open CutTopologyCuffAxes CutTopologyCuffCylinder CutTopologyCutCore CutTopologyTruncation
open MetricPants.LiftedSides (projection_open)
open scoped UpperHalfPlane

variable {X : Surface} {c : Fin 3 → SimpleGeodesic X}
variable {A : CuffAxes c} {D : CuffCollars c} {x : ℍ}

private theorem exists_projection_injOn_ball (X : Surface) (w : ℍ) :
    ∃ r > 0, InjOn X.projection (ball w r) := by
  obtain ⟨r, hr, hd⟩ := projection_local_distance X w
  refine ⟨r, hr, fun y hy z hz h => ?_⟩
  have ht := hd y hy z hz
  rw [h, (intrinsicPseudoMetric X).edist_self] at ht
  exact edist_eq_zero.mp ht.symm

private theorem strictHalf_of_preconnected {Y : Type*} [TopologicalSpace Y] {S : Set Y}
    {f : Y → ℝ} (hS : IsPreconnected S) (hf : Continuous f) (hn : ∀ z ∈ S, f z ≠ 0)
    {z : Y} (hz : z ∈ S) (b : Bool) (hb : z ∈ strictHalf f b) :
    S ⊆ strictHalf f b := by
  rcases hS.mapsTo_Ioi_or_Iio hf.continuousOn hn with h | h
  · cases b
    · exact (not_lt_of_ge (show 0 ≤ f z from (show 0 < f z from h hz).le)
        (show f z < 0 from hb)).elim
    · exact h
  · cases b
    · exact h
    · exact (not_lt_of_ge (show f z ≤ 0 from (show f z < 0 from h hz).le)
        (show 0 < f z from hb)).elim

private theorem face_mem_closure_inwardHalf (P : MarkedPolygonFamily A D x) (q : FanFace P)
    {w : ℍ} (hw : w ∈ openSpoke (baseLeft q.2) (baseRight q.2)) :
    w ∈ closure (strictHalf (baseHeight P q) (baseInward P q)) :=
  openSpoke_mem_closure_strictHalf (base_marks P q).2.2.1 hw (baseInward P q)

private theorem native_face_neighborhood (P : MarkedPolygonFamily A D x) (q : FanFace P)
    (u : faceDomain P q) (hu : u.val ∈ openSpoke (baseLeft q.2) (baseRight q.2))
    (a : Fin 3 × Bool) (ha : closedFaceMap P q u ∈ boundary D a) :
    ∃ V : Set ℍ, IsOpen V ∧ u.val ∈ V ∧ InjOn X.projection V ∧
      (∀ z ∈ V, X.projection z ∈ (⋃ i, range (c i).path) ↔ baseHeight P q z = 0) ∧
      (∀ z ∈ V, z ∈ interior (faceDomain P q) ↔ z ∈ strictHalf (baseHeight P q) (baseInward P q)) ∧
      (∀ z ∈ V, z ∈ interior (faceDomain P q) → X.projection z ∈ signedOpenHalf D a) := by
  obtain ⟨r, hr, hi⟩ := exists_projection_injOn_ball X u.val
  have hball : ∀ᶠ z in 𝓝 u.val, z ∈ ball u.val r := ball_mem_nhds _ hr
  have hzero := base_projection_mem_cuffs_iff_height_zero_near P q hu
    (mem_iUnion.mpr ⟨a.1, projection_mem_cuff_of_closedFace_label P q u a ha⟩)
  have hface := base_interior_iff_strictHalf_near P q hu
  have hside := face_interior_projects_to_signedHalf_near P q u a ha
  obtain ⟨V, hV, hVo, huV⟩ := _root_.mem_nhds_iff.mp (hball.and (hzero.and (hface.and hside)))
  exact ⟨V, hVo, huV, hi.mono (fun z hz => (hV hz).1), fun z hz => (hV hz).2.1,
    fun z hz => (hV hz).2.2.1, fun z hz => (hV hz).2.2.2⟩

/-- A collar neighborhood on the side of a cuff slot is filled by projected
interior points of that face. The proof uses a local projection branch at
the chosen lift and applies also when that base is a Dirichlet side. -/
theorem exists_cuff_neighborhood_filled_by_face (P : MarkedPolygonFamily A D x) (q : FanFace P)
    (u : faceDomain P q) (hu : u.val ∈ openSpoke (baseLeft q.2) (baseRight q.2))
    (a : Fin 3 × Bool) (ha : closedFaceMap P q u ∈ boundary D a) :
    ∃ U : Set X.carrier, IsOpen U ∧ X.projection u.val ∈ U ∧
      U ∩ signedOpenHalf D a ⊆ X.projection '' interior (faceDomain P q) := by
  obtain ⟨V, hVo, huV, hinj, hzero, hface, hside⟩ := native_face_neighborhood P q u hu a ha
  let F : V → X.carrier := fun z => X.projection z.val
  have hF : IsOpenEmbedding F :=
    IsOpenEmbedding.of_continuous_injective_isOpenMap
      ((projection_continuous X).comp continuous_subtypeVal)
      (fun y z h => Subtype.ext (hinj y.property z.property h))
      ((projection_open X).comp hVo.isOpenMap_subtypeVal)
  have hVr : range F = X.projection '' V := by
    ext y
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨z.val, z.property, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨⟨z, hz⟩, rfl⟩
  have hS := (projection_open X _ hVo).mem_nhds (mem_image_of_mem X.projection huV)
  obtain ⟨U, hUo, huU, hUV, hUc, _⟩ :=
    exists_signed_neighborhood D a (projection_mem_cuff_of_closedFace_label P q u a ha) hS
  let T := F ⁻¹' (U ∩ signedOpenHalf D a)
  have hrange : U ∩ signedOpenHalf D a ⊆ range F := inter_subset_left.trans (hVr.symm ▸ hUV)
  have hT : IsPreconnected T := by
    apply hF.isInducing.isPreconnected_image.mp
    rw [show T = F ⁻¹' (U ∩ signedOpenHalf D a) from rfl, image_preimage_eq_of_subset hrange]
    exact hUc
  let H : V → ℝ := fun z => baseHeight P q z.val
  have hH : Continuous H := (baseHeight_continuous P q).comp continuous_subtypeVal
  have hn : ∀ z ∈ T, H z ≠ 0 := by
    intro z hz he
    have hs : X.projection z.val ∈ signedOpenHalf D a := hz.2
    exact signedOpenHalf_subset_offCuff D a hs ((hzero z.val z.property).mpr he)
  have hN : (X.projection ⁻¹' U ∩ V) ∈ 𝓝 u.val :=
    ((hUo.preimage (projection_continuous X)).inter hVo).mem_nhds ⟨huU, huV⟩
  obtain ⟨z, ⟨hzU, hzV⟩, hzH⟩ :=
    (mem_closure_iff_nhds.mp (face_mem_closure_inwardHalf P q hu)) _ hN
  have hzS : (⟨z, hzV⟩ : V) ∈ T :=
    ⟨hzU, hside z hzV ((hface z hzV).mpr hzH)⟩
  have hfill := strictHalf_of_preconnected hT hH hn hzS (baseInward P q) hzH
  refine ⟨U, hUo, huU, fun y hy => ?_⟩
  obtain ⟨v, hv⟩ := hrange hy
  have hvT : v ∈ T := by
    change F v ∈ U ∩ signedOpenHalf D a
    rw [hv]
    exact hy
  exact ⟨v.val, (hface v.val v.property).mpr (hfill hvT), hv⟩

end Bolza.PaperSkeleton.BersDraft.CutMeshExistCuffProjectionFill
