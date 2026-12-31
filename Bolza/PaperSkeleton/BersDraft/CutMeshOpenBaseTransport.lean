/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutMeshPairedBaseEndpoints
public import Bolza.PaperSkeleton.BersDraft.CutMeshSameLiftBaseEndpoints

@[expose] public section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshOpenBaseTransport

open Set Model Geodesics
open CutMeshBaseDeckOverlap CutMeshClosedFan CutMeshFaceFibres CutMeshFanBases CutMeshPolygonMarks
open CutMeshPairedBaseEndpoints CutMeshSameLiftBaseEndpoints CutMeshTriangleBoundary
open CutTopologyCuffAxes CutTopologyCuffCylinder CutTopologyMarkedEdgePairing
open ThinPartNativeHalfspaces
open scoped UpperHalfPlane

variable {X : Surface} {c : Fin 3 → SimpleGeodesic X}
variable {A : CuffAxes c} {D : CuffCollars c} {x : ℍ}

private theorem openSpoke_eq_of_endpoints {p q r s : ℍ}
    (h : (p = r ∧ q = s) ∨ (p = s ∧ q = r)) :
    openSpoke p q = openSpoke r s := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact congrArg (fun T => coordinates ⁻¹' T) (openSegment_symm ℝ _ _)

/-- A contact of base interiors in the cut determines a deck map between
the full upstairs open bases. -/
theorem openBases_transport_of_contact (P : MarkedPolygonFamily A D x)
    {q r : FanFace P} {u : faceDomain P q} {v : faceDomain P r}
    (hu : u.val ∈ openSpoke (baseLeft q.2) (baseRight q.2))
    (hv : v.val ∈ openSpoke (baseLeft r.2) (baseRight r.2))
    (he : closedFaceMap P q u = closedFaceMap P r v) :
    ∃ g : X.group, (g : ℍ ≃ᵢ ℍ) u.val = v.val ∧
      (g : ℍ ≃ᵢ ℍ) '' openSpoke (baseLeft q.2) (baseRight q.2) =
        openSpoke (baseLeft r.2) (baseRight r.2) := by
  obtain ⟨g, hg⟩ := ((closedFaceMap_eq_iff_deck_and_boundary P q r u v).mp he).1
  refine ⟨g, hg, ?_⟩
  by_cases h1 : g = 1
  · subst g
    have huv : u.val = v.val := hg
    have hsame := endpoints_eq_of_same_lift_contact P hu (huv.symm ▸ hv)
    change id '' openSpoke (baseLeft q.2) (baseRight q.2) = _
    rw [image_id]
    exact openSpoke_eq_of_endpoints hsame
  · let k : X.group := g⁻¹
    have hk : k ≠ 1 := fun h => h1 (inv_eq_one.mp h)
    have hdeck : (k : ℍ ≃ᵢ ℍ).symm u.val = v.val := hg
    obtain ⟨⟨hpE, hqE⟩, _⟩ := base_endpoints_mem_paired_overlaps P hu hv k hdeck
    have htransport := paired_open_spoke X x k hk hpE hqE (base_marks P q).2.2.1
    have hmatch := endpoints_eq_of_nonidentity_deck_contact P hu hv k hk hdeck
    exact htransport.trans (openSpoke_eq_of_endpoints hmatch)

end Bolza.PaperSkeleton.BersDraft.CutMeshOpenBaseTransport
