/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutMeshBaseDeckOverlap
public import Bolza.PaperSkeleton.BersDraft.CutMeshOverlapBaseMatch
import Bolza.PaperSkeleton.BersDraft.CutTopologyFrontierSpokeSupport
import Mathlib.Tactic.Linarith

@[expose] public section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshSameLiftBaseEndpoints

open Set Topology Model Geodesics
open CutMeshBaseDeckOverlap CutMeshClosedFan CutMeshFanBases CutMeshMarkedLine
open CutMeshOverlapBaseMatch CutMeshOverlapSpoke CutMeshPolygonMarks CutMeshTriangleBoundary
open CutTopologyCuffAxes CutTopologyCuffCylinder CutTopologyDirichletChambers
open CutTopologyPolygonBoundary CutTopologyFrontierSpokeSupport
open HyperbolicPolygons.Lines
open ThinPartNativeHalfspaces ThinPartFanMeasure ThinPartFanTriangles ThinPartCellSides
open scoped UpperHalfPlane

variable {X : Surface} {c : Fin 3 → SimpleGeodesic X}
variable {A : CuffAxes c} {D : CuffCollars c} {x : ℍ}

private theorem base_mem_frontier (P : MarkedPolygonFamily A D x)
    (q : FanFace P) {w : ℍ} (hw : w ∈ spoke (baseLeft q.2) (baseRight q.2)) :
    coordinates w ∈ frontier (weakRegion A x (P.center q.1).val) := by
  rw [P.region_eq q.1]
  exact (base_spec q.2).2.2.2.2.1 ((spoke_mem_iff _ _ _).mp hw)

private theorem base_endpoints_on_cuff (P : MarkedPolygonFamily A D x) {q : FanFace P}
    {w : ℍ} (hw : w ∈ openSpoke (baseLeft q.2) (baseRight q.2))
    (i : CellWall A x) (hi : w ∈ (wall i).carrier) :
    baseLeft q.2 ∈ (wall i).carrier ∧ baseRight q.2 ∈ (wall i).carrier := by
  have h := frontier_spoke_subset_cuff_of_open_contact (P.center q.1).property.1
    (fun z hz => base_mem_frontier P q hz) hw i hi
  exact ⟨h ((spoke_mem_iff _ _ _).mpr (left_mem_segment ℝ _ _)),
    h ((spoke_mem_iff _ _ _).mpr (right_mem_segment ℝ _ _))⟩

private theorem cuff_line_has_direction (L : GeodesicLine) :
    2 * L.outward.1 ≠ 0 ∨ L.outward.2.1 - L.outward.2.2 ≠ 0 := by
  by_contra! h
  have h₁ : L.outward.1 = 0 := by linarith only [h.1]
  have h₂ : L.outward.2.1 = L.outward.2.2 := sub_eq_zero.mp h.2
  have hunit : L.outward.1 * L.outward.1 + L.outward.2.1 * L.outward.2.1 -
      L.outward.2.2 * L.outward.2.2 = 1 := L.unit
  rw [h₁, h₂] at hunit
  linarith only [hunit]

/-- Two open bases meeting at the same lift agree in endpoint order or in
reverse order. The active support is a cell side or a lifted cuff. -/
theorem endpoints_eq_of_same_lift_contact (P : MarkedPolygonFamily A D x)
    {q r : FanFace P} {w : ℍ}
    (hw₁ : w ∈ openSpoke (baseLeft q.2) (baseRight q.2))
    (hw₂ : w ∈ openSpoke (baseLeft r.2) (baseRight r.2)) :
    (baseLeft q.2 = baseLeft r.2 ∧ baseRight q.2 = baseRight r.2) ∨
    (baseLeft q.2 = baseRight r.2 ∧ baseRight q.2 = baseLeft r.2) := by
  obtain ⟨hp, hq, hpq, hg₁⟩ := base_marks P q
  obtain ⟨hr, hs, hrs, hg₂⟩ := base_marks P r
  by_cases hw : w ∈ frontier (ThinPartNativeDirichlet.cell X.group x)
  · letI compactQuotient : CompactSpace (ThinPartEmbeddedCollar.Ambient X.group) :=
      X.quotient.symm.compactSpace
    obtain ⟨g, hg, hwE⟩ := (frontier_iff_overlap X.group X.disjoint x w).mp hw
    obtain ⟨hpE, hqE⟩ := endpoints_mem_overlap_of_open_contact
      (P.marksInCell hp) (P.marksInCell hq) hw₁ hwE
    obtain ⟨hrE, hsE⟩ := endpoints_mem_overlap_of_open_contact
      (P.marksInCell hr) (P.marksInCell hs) hw₂ hwE
    exact endpoints_eq_of_common_overlap X x g hg ⟨hp, hpE⟩ ⟨hq, hqE⟩ ⟨hr, hrE⟩ ⟨hs, hsE⟩
      hpq hrs hg₁ hg₂ hw₁ hw₂
  · have hwS := ((openSpoke_eq_sdiff hpq).le hw₁).1
    have hwall : w ∈ ⋃ i : CellWall A x, (wall i).carrier := by
      by_contra hnone
      exact hw (mem_cell_frontier_of_region_frontier (P.center q.1).property.1
        (base_mem_frontier P q hwS) hnone)
    obtain ⟨i, hi⟩ := mem_iUnion.mp hwall
    obtain ⟨hpL, hqL⟩ := base_endpoints_on_cuff P hw₁ i hi
    obtain ⟨hrL, hsL⟩ := base_endpoints_on_cuff P hw₂ i hi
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

end Bolza.PaperSkeleton.BersDraft.CutMeshSameLiftBaseEndpoints
