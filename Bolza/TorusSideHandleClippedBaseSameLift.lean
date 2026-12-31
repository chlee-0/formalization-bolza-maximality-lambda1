/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.TorusSideHandleClippedBaseData
import all Bolza.PaperSkeleton.BersDraft.CutMeshSameLiftBaseEndpoints
import Bolza.PaperSkeleton.BersDraft.CutTopologyFrontierSpokeSupport

@[expose] public section
set_option autoImplicit false

namespace Bolza.TorusSideHandleClippedBaseSameLift

open Set Topology PaperSkeleton.Model PaperSkeleton.Geodesics
open PaperSkeleton.BersDraft
open CutMeshFanBases CutMeshMarkedLine CutMeshOverlapSpoke CutMeshOverlapBaseMatch CutMeshTriangleBoundary
open CutMeshSameLiftBaseEndpoints
open CutTopologyDirichletChambers CutTopologyFrontierSpokeSupport
open HyperbolicPolygons.Lines
open ThinPartNativeHalfspaces ThinPartCellSides
open TorusTwoHoledCutMarkedClipping TorusTwoHoledCutClippedTriangles TorusSideHandleClippedBaseData
open scoped UpperHalfPlane

variable {X : Surface} {n : ℕ} {c : Fin n → SimpleGeodesic X} {o : ℍ}

/-- Same-lift contact of the actual marked bases is either on a cell
wall or on an active cuff support. Both cases identify the endpoints. -/
theorem clipped_base_same_lift_endpoints (P : MarkedClipping c o) {q r : Face P} {w : ℍ}
    (hw₁ : w ∈ openSpoke (baseLeft q.2) (baseRight q.2))
    (hw₂ : w ∈ openSpoke (baseLeft r.2) (baseRight r.2)) :
    (baseLeft q.2 = baseLeft r.2 ∧ baseRight q.2 = baseRight r.2) ∨
    (baseLeft q.2 = baseRight r.2 ∧ baseRight q.2 = baseLeft r.2) := by
  obtain ⟨hp, hq, hpq, hg₁⟩ := clipped_base_marks P q
  obtain ⟨hr, hs, hrs, hg₂⟩ := clipped_base_marks P r
  by_cases hw : w ∈ frontier (ThinPartNativeDirichlet.cell X.group o)
  · letI compactQuotient : CompactSpace (ThinPartEmbeddedCollar.Ambient X.group) :=
      X.quotient.symm.compactSpace
    obtain ⟨g, hg, hwE⟩ := (frontier_iff_overlap X.group X.disjoint o w).mp hw
    obtain ⟨hpE, hqE⟩ := endpoints_mem_overlap_of_open_contact
      (P.marksInCell hp) (P.marksInCell hq) hw₁ hwE
    obtain ⟨hrE, hsE⟩ := endpoints_mem_overlap_of_open_contact
      (P.marksInCell hr) (P.marksInCell hs) hw₂ hwE
    exact endpoints_eq_of_common_overlap X o g hg ⟨hp, hpE⟩ ⟨hq, hqE⟩ ⟨hr, hrE⟩ ⟨hs, hsE⟩
      hpq hrs hg₁ hg₂ hw₁ hw₂
  · have hwS := ((openSpoke_eq_sdiff hpq).le hw₁).1
    have hwall : w ∈ ⋃ i : CellWall P.axes o, (wall i).carrier := by
      by_contra hnone
      exact hw (mem_cell_frontier_of_region_frontier (P.center q.1).property.1
        (clipped_base_mem_frontier P q hwS) hnone)
    obtain ⟨i, hi⟩ := mem_iUnion.mp hwall
    obtain ⟨hpL, hqL⟩ := clipped_base_endpoints_on_cuff P hw₁ i hi
    obtain ⟨hrL, hsL⟩ := clipped_base_endpoints_on_cuff P hw₂ i hi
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
      (hcoord _ hpL) (hcoord _ hqL) (hcoord _ hrL) (hcoord _ hsL) hg₁ hg₂ hw₁ hw₂

end Bolza.TorusSideHandleClippedBaseSameLift
