/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutMeshFaceFibres
public import Bolza.PaperSkeleton.BersDraft.CutMeshOverlapSpoke

@[expose] public section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshBaseDeckOverlap

open Set Model Geodesics
open CutMeshClosedFan CutMeshFaceFibres CutMeshFanBases CutMeshOverlapSpoke
open CutMeshPolygonMarks CutMeshTriangleBoundary
open CutTopologyCuffAxes CutTopologyCuffCylinder
open ThinPartBisectorMeasure
open scoped UpperHalfPlane

variable {X : Surface} {c : Fin 3 → SimpleGeodesic X}
variable {A : CuffAxes c} {D : CuffCollars c} {x : ℍ}

/-- The endpoints of each base are distinct consecutive marks. -/
theorem base_marks (P : MarkedPolygonFamily A D x) (q : FanFace P) :
    baseLeft q.2 ∈ P.marks ∧ baseRight q.2 ∈ P.marks ∧ baseLeft q.2 ≠ baseRight q.2 ∧
      Disjoint P.marks (openSpoke (baseLeft q.2) (baseRight q.2)) := by
  have h := (base_spec q.2).2
  refine ⟨mem_marks_of_coordinates_mem h.1, mem_marks_of_coordinates_mem h.2.1,
    fun he => h.2.2.1 (congrArg ThinPartNativeHalfspaces.coordinates he), ?_⟩
  exact Set.disjoint_left.mpr (fun _ hw ho => Set.disjoint_left.mp h.2.2.2.2
    (mem_image_of_mem ThinPartNativeHalfspaces.coordinates hw) ho)

/-- If two open bases meet under inverse deck transport, their endpoints
lie on the source and receiving overlaps for that same transport. -/
theorem base_endpoints_mem_paired_overlaps (P : MarkedPolygonFamily A D x)
    {q r : FanFace P} {u : faceDomain P q} {v : faceDomain P r}
    (hu : u.val ∈ openSpoke (baseLeft q.2) (baseRight q.2))
    (hv : v.val ∈ openSpoke (baseLeft r.2) (baseRight r.2))
    (g : X.group) (hdeck : (g : ℍ ≃ᵢ ℍ).symm u.val = v.val) :
    (baseLeft q.2 ∈ cellOverlap X.group x g ∧ baseRight q.2 ∈ cellOverlap X.group x g) ∧
      (baseLeft r.2 ∈ cellOverlap X.group x g⁻¹ ∧ baseRight r.2 ∈ cellOverlap X.group x g⁻¹) := by
  let e := (g : ℍ ≃ᵢ ℍ)
  have huv : e v.val = u.val := by
    rw [← hdeck]
    exact e.apply_symm_apply u.val
  have huE : u.val ∈ cellOverlap X.group x g :=
    ⟨faceLift_mem_cell P q u, v.val, faceLift_mem_cell P r v, huv⟩
  have hvE : v.val ∈ cellOverlap X.group x g⁻¹ :=
    (cellOverlap_paired X.group x g) ▸ ⟨u.val, huE, hdeck⟩
  have hends (s : FanFace P) :
      baseLeft s.2 ∈ ThinPartNativeDirichlet.cell X.group x ∧
        baseRight s.2 ∈ ThinPartNativeDirichlet.cell X.group x :=
    ⟨P.marksInCell (base_marks P s).1, P.marksInCell (base_marks P s).2.1⟩
  exact ⟨endpoints_mem_overlap_of_open_contact (hends q).1 (hends q).2 hu huE,
    endpoints_mem_overlap_of_open_contact (hends r).1 (hends r).2 hv hvE⟩

end Bolza.PaperSkeleton.BersDraft.CutMeshBaseDeckOverlap
