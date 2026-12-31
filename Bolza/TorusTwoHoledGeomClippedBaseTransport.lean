/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.TorusTwoHoledGeomClippedRadialSewing
import all Bolza.PaperSkeleton.BersDraft.CutMeshSameLiftBaseEndpoints
import all Bolza.TorusTwoHoledGeomClippedRadialSewing
import all Bolza.TorusTwoHoledGeomClippedParentSides
import Bolza.PaperSkeleton.BersDraft.CutMeshRegionInterior
import Bolza.PaperSkeleton.BersDraft.CutTopologyMarkedEdgePairing
import Bolza.PaperSkeleton.Straightening.Simplicity

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.TorusTwoHoledGeomClippedBaseTransport

open Set Topology PaperSkeleton.Model PaperSkeleton.Geodesics
open PaperSkeleton.BersDraft
open CutMeshTriangleBoundary CutMeshFanBases CutMeshOverlapSpoke CutMeshOverlapBaseMatch
open CutMeshEqualityPantsNativeHeight (vertexSet)
open CutMeshEqualityPantsNativeChildSide (edge_vertices)
open CutMeshEqualityPantsNativeSideConverse (edge_end_ne)
open CutMeshEqualityPantsNativeEdgeSupport
open CutMeshSameLiftBaseEndpoints CutMeshMarkedLine CutTopologyMarkedEdgePairing
open CutMeshRegionInterior (weakRegion_eq_of_interior_contact)
open CutTopologyPolygonBoundary CutTopologyDirichletChambers CutTopologyFrontierSpokeSupport
open HyperbolicPolygons.Lines
open ThinPartNativeDirichlet ThinPartNativeHalfspaces ThinPartFanMeasure ThinPartFanTriangles
open ThinPartCellSides ThinPartBisectorMeasure ThinPartCellGluing ThinPartCellRadial ThinPartEmbeddedCollar
open PaperSkeleton.Straightening.Simplicity (projection_eq_iff_deck)
open TorusTwoHoledCutIndexedCore TorusTwoHoledCutCompatibleCore TorusTwoHoledCutMarkedClipping
open TorusTwoHoledCutClippedTriangles TorusTwoHoledGeomClippedFaceSelection
open TorusTwoHoledGeomClippedParentReadout TorusTwoHoledGeomClippedParentSides
open TorusTwoHoledGeomClippedRadialSewing
open scoped UpperHalfPlane

variable {X : Surface} {n : ℕ} {c : Fin n → SimpleGeodesic X} {A : Collars c}
variable {o : ℍ} {C : CompatibleCore A} {M : MarkedClipping c o} {d : ℕ}

private theorem clipped_base_marks (q : Face M) :
    baseLeft q.2 ∈ M.marks ∧ baseRight q.2 ∈ M.marks ∧ baseLeft q.2 ≠ baseRight q.2 ∧
      Disjoint M.marks (openSpoke (baseLeft q.2) (baseRight q.2)) := by
  have h := (base_spec q.2).2
  exact ⟨mem_marks_of_coordinates_mem h.1, mem_marks_of_coordinates_mem h.2.1,
    fun he => h.2.2.1 (congrArg coordinates he),
    disjoint_left.mpr (fun _ hw ho => disjoint_left.mp h.2.2.2.2 (mem_image_of_mem coordinates hw) ho)⟩

private theorem base_at_frontier (q : Face M) {w : ℍ}
    (hw : w ∈ spoke (baseLeft q.2) (baseRight q.2)) :
    coordinates w ∈ frontier (weakRegion M.axes o (M.center q.1).val) := by
  rw [M.region_eq q.1]
  exact (base_spec q.2).2.2.2.2.1 ((spoke_mem_iff _ _ _).mp hw)

private theorem base_ends_on_wall {q : Face M} {w : ℍ}
    (hw : w ∈ openSpoke (baseLeft q.2) (baseRight q.2)) (i : CellWall M.axes o)
    (hi : w ∈ (wall i).carrier) :
    baseLeft q.2 ∈ (wall i).carrier ∧ baseRight q.2 ∈ (wall i).carrier := by
  have h := frontier_spoke_subset_cuff_of_open_contact (M.center q.1).property.1
    (fun _ hz => base_at_frontier q hz) hw i hi
  exact ⟨h ((spoke_mem_iff _ _ _).mpr (left_mem_segment ℝ _ _)),
    h ((spoke_mem_iff _ _ _).mpr (right_mem_segment ℝ _ _))⟩

private theorem base_pair_eq_at_same_lift {q r : Face M} {w : ℍ}
    (hu : w ∈ openSpoke (baseLeft q.2) (baseRight q.2))
    (hv : w ∈ openSpoke (baseLeft r.2) (baseRight r.2)) :
    s(baseLeft q.2, baseRight q.2) = s(baseLeft r.2, baseRight r.2) := by
  obtain ⟨hp, hq, hpq, hg₁⟩ := clipped_base_marks q
  obtain ⟨hr, hs, hrs, hg₂⟩ := clipped_base_marks r
  apply Sym2.eq_iff.mpr
  by_cases hw : w ∈ frontier (cell X.group o)
  · letI compactQuotient : CompactSpace (ThinPartEmbeddedCollar.Ambient X.group) :=
      X.quotient.symm.compactSpace
    obtain ⟨g, hg, hwE⟩ := (frontier_iff_overlap X.group X.disjoint o w).mp hw
    obtain ⟨hpE, hqE⟩ := endpoints_mem_overlap_of_open_contact
      (M.marksInCell hp) (M.marksInCell hq) hu hwE
    obtain ⟨hrE, hsE⟩ := endpoints_mem_overlap_of_open_contact
      (M.marksInCell hr) (M.marksInCell hs) hv hwE
    exact endpoints_eq_of_common_overlap X o g hg ⟨hp, hpE⟩ ⟨hq, hqE⟩ ⟨hr, hrE⟩ ⟨hs, hsE⟩
      hpq hrs hg₁ hg₂ hu hv
  · have hwS := openSpoke_subset_spoke _ _ hu
    have hwall : w ∈ ⋃ i : CellWall M.axes o, (wall i).carrier := by
      by_contra hnone
      exact hw (mem_cell_frontier_of_region_frontier (M.center q.1).property.1
        (base_at_frontier q hwS) hnone)
    obtain ⟨i, hi⟩ := mem_iUnion.mp hwall
    obtain ⟨hpL, hqL⟩ := base_ends_on_wall hu i hi
    obtain ⟨hrL, hsL⟩ := base_ends_on_wall hv i hi
    let L := wall i
    have hcoord (z : ℍ) (hz : z ∈ L.carrier) :
        (2 * L.outward.1) * (coordinates z).1 +
          (L.outward.2.1 - L.outward.2.2) * (coordinates z).2 +
          (-(L.outward.2.1 + L.outward.2.2)) = 0 := by
      change (2 * L.outward.1) * z.re +
        (L.outward.2.1 - L.outward.2.2) * (z.re ^ 2 + z.im ^ 2) +
        (-(L.outward.2.1 + L.outward.2.2)) = 0
      rw [← sub_eq_add_neg]
      exact (carrier_iff_equation L z).mp hz
    exact endpoints_eq_of_common_affine_line (cuff_line_has_direction L) hp hq hr hs hpq hrs
      (hcoord _ hpL) (hcoord _ hqL) (hcoord _ hrL) (hcoord _ hsL) hg₁ hg₂ hu hv

/-- Contact of two original open bases determines the transport of
their marked endpoint pairs, even across the seam of the Dirichlet cell. -/
theorem clipped_base_deck_endpoints (S : ClippedFaceSelection C M d) {q r : Face M}
    (u : (nativeTriangle M q).region) (v : (nativeTriangle M r).region)
    (hu : u.val ∈ openSpoke (baseLeft q.2) (baseRight q.2))
    (hv : v.val ∈ openSpoke (baseLeft r.2) (baseRight r.2))
    (h : parentCutPoint S q u = parentCutPoint S r v) :
    ∃ g : X.group, (g : ℍ ≃ᵢ ℍ) u.val = v.val ∧
      s((g : ℍ ≃ᵢ ℍ) (baseLeft q.2), (g : ℍ ≃ᵢ ℍ) (baseRight q.2)) =
        s(baseLeft r.2, baseRight r.2) := by
  obtain ⟨g, hmove⟩ := (projection_eq_iff_deck X _ _).mp (projected_parent_contact S h)
  refine ⟨g, hmove, ?_⟩
  by_cases hg : g = 1
  · subst g
    have he : u.val = v.val := hmove
    exact base_pair_eq_at_same_lift hu (he.symm ▸ hv)
  · let e : ℍ ≃ᵢ ℍ := g
    let k : X.group := g⁻¹
    have hne : k ≠ 1 := fun he => hg (inv_eq_one.mp he)
    have huE : u.val ∈ cellOverlap X.group o k :=
      ⟨clipped_parent_subset_cell q u.property, v.val, clipped_parent_subset_cell r v.property, by
        change e.symm v.val = u.val
        rw [← hmove]
        exact e.symm_apply_apply u.val⟩
    have hvE : v.val ∈ cellOverlap X.group o k⁻¹ :=
      (cellOverlap_paired X.group o k) ▸ ⟨u.val, huE, hmove⟩
    obtain ⟨hp, hq, hpq, hdq⟩ := clipped_base_marks q
    obtain ⟨hr, hs, hrs, hdr⟩ := clipped_base_marks r
    obtain ⟨hpE, hqE⟩ := endpoints_mem_overlap_of_open_contact
      (M.marksInCell hp) (M.marksInCell hq) hu huE
    obtain ⟨hrE, hsE⟩ := endpoints_mem_overlap_of_open_contact
      (M.marksInCell hr) (M.marksInCell hs) hv hvE
    have hpair := M.pairedMarks k
    have hp' : e (baseLeft q.2) ∈ M.marks ∩ cellOverlap X.group o k⁻¹ :=
      hpair ▸ mem_image_of_mem (⇑e) ⟨hp, hpE⟩
    have hq' : e (baseRight q.2) ∈ M.marks ∩ cellOverlap X.group o k⁻¹ :=
      hpair ▸ mem_image_of_mem (⇑e) ⟨hq, hqE⟩
    have hopen : e '' openSpoke (baseLeft q.2) (baseRight q.2) =
        openSpoke (e (baseLeft q.2)) (e (baseRight q.2)) :=
      paired_open_spoke X o k hne hpE hqE hpq
    exact Sym2.eq_iff.mpr (endpoints_eq_of_common_overlap X o k⁻¹ (fun h => hne (inv_eq_one.mp h))
      hp' hq' ⟨hr, hrE⟩ ⟨hs, hsE⟩ (e.injective.ne hpq) hrs
      (paired_openSpoke_disjoint_marks k hne hpq hpE hqE hpair hdq) hdr
      (hopen.le ⟨u.val, hu, hmove⟩) hv)

private theorem marked_of_projected_contact {u v : ℍ} (hu : u ∈ cell X.group o)
    (hv : v ∈ M.marks) (h : X.projection v = X.projection u) : u ∈ M.marks := by
  obtain ⟨g, hg⟩ := (projection_eq_iff_deck X v u).mp h
  let k : X.group := g⁻¹
  have hk : (k : ℍ ≃ᵢ ℍ).symm v = u := hg
  have hu' : (k : ℍ ≃ᵢ ℍ) u = v := by
    rw [← hk]
    exact (k : ℍ ≃ᵢ ℍ).apply_symm_apply v
  have hvE : v ∈ cellOverlap X.group o k := ⟨M.marksInCell hv, u, hu, hu'⟩
  have h' : u ∈ (k : ℍ ≃ᵢ ℍ).symm '' (M.marks ∩ cellOverlap X.group o k) := ⟨v, ⟨hv, hvE⟩, hk⟩
  rw [M.pairedMarks k] at h'
  exact h'.1

private theorem base_avoids_receiving_center (S : ClippedFaceSelection C M d) {q r : Face M}
    (u : (nativeTriangle M q).region) (v : (nativeTriangle M r).region)
    (hu : u.val ∈ openSpoke (baseLeft q.2) (baseRight q.2))
    (h : parentCutPoint S q u = parentCutPoint S r v) : v.val ≠ (M.center r.1).val := by
  intro hv
  have hI : coordinates v.val ∈ interior (weakRegion M.axes o (M.center r.1).val) := by
    rw [hv]
    exact (M.center r.1).property.2
  have hc := (coordinates_mem_interior X.group o v.val).mp (interior_mono inter_subset_left hI)
  have hp := (projected_parent_contact S h).symm
  have ha := X.quotient.injective ((X.projection_eq v.val).trans (hp.trans (X.projection_eq u.val).symm))
  have he := interior_fiber_unique X.group X.disjoint o v.val u.val hc
    (clipped_parent_subset_cell q u.property) ha
  have huR : coordinates u.val ∈ weakRegion M.axes o (M.center q.1).val := by
    rw [M.region_eq q.1]
    exact triangle_subset_region M q u.property
  rw [← he] at hI
  have hreg := weakRegion_eq_of_interior_contact (M.center r.1).property.1 (M.center q.1).property.1 hI huR
  rw [hreg] at hI
  exact (base_at_frontier q (openSpoke_subset_spoke _ _ hu)).2 hI

/-- A receiving point on a parent boundary lies on its open base if
its cut value is the value of an open base point. -/
theorem clipped_receiving_open_base (S : ClippedFaceSelection C M d) {q r : Face M}
    (u : (nativeTriangle M q).region) (v : (nativeTriangle M r).region)
    (hu : u.val ∈ openSpoke (baseLeft q.2) (baseRight q.2))
    (hv : v.val ∉ interior (nativeTriangle M r).region)
    (h : parentCutPoint S q u = parentCutPoint S r v) :
    v.val ∈ openSpoke (baseLeft r.2) (baseRight r.2) := by
  have hvN : v.val ∉ vertexSet (nativeTriangle M r) := by
    intro he
    change v.val ∈ ({(M.center r.1).val, baseLeft r.2, baseRight r.2} : Set ℍ) at he
    have hmarks : v.val ∉ M.marks := fun hm =>
      disjoint_left.mp (clipped_base_marks q).2.2.2
        (marked_of_projected_contact (clipped_parent_subset_cell q u.property) hm
          (projected_parent_contact S h).symm) hu
    rcases mem_insert_iff.mp he with he | he
    · exact base_avoids_receiving_center S u v hu h he
    · rcases mem_insert_iff.mp he with he | he
      · exact hmarks (he.symm ▸ (clipped_base_marks r).1)
      · exact hmarks ((mem_singleton_iff.mp he).symm ▸ (clipped_base_marks r).2.1)
  let T := nativeTriangle M r
  have hd := triangle_nondegenerate M r
  obtain ⟨j, hj⟩ := exists_slotSpoke_of_boundary hd v.property hv
  have hEdge := TorusTwoHoledGeomClippedLeafParameters.native_corner_edge T j
  obtain ⟨h₀, h₁⟩ := edge_vertices hEdge
  have hOpen : v.val ∈ slotOpenSpoke T j :=
    (openSpoke_eq_sdiff (edge_end_ne T hd hEdge)).symm.le ⟨hj, fun he => hvN (pair_subset h₀ h₁ he)⟩
  by_cases hj1 : j = 1
  · subst j
    exact hOpen
  · obtain ⟨hvu, hreg, hI⟩ := radial_contact_eq_region S hj1 v u hOpen h.symm
    rw [hvu, hreg] at hI
    exact ((base_at_frontier q (openSpoke_subset_spoke _ _ hu)).2 hI).elim

end Bolza.TorusTwoHoledGeomClippedBaseTransport
