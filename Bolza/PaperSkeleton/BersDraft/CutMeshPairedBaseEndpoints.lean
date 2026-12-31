/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutMeshBaseDeckOverlap
public import Bolza.PaperSkeleton.BersDraft.CutMeshOverlapBaseMatch

@[expose] public section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshPairedBaseEndpoints

open Set Model Geodesics
open CutMeshBaseDeckOverlap CutMeshClosedFan CutMeshFanBases CutMeshOverlapBaseMatch
open CutMeshOverlapSpoke CutMeshPolygonMarks CutMeshTriangleBoundary
open CutTopologyCuffAxes CutTopologyCuffCylinder CutTopologyMarkedEdgePairing
open ThinPartNativeHalfspaces ThinPartBisectorMeasure
open scoped UpperHalfPlane

variable {X : Surface} {c : Fin 3 → SimpleGeodesic X}
variable {A : CuffAxes c} {D : CuffCollars c} {x : ℍ}

/-- At a base-to-base contact via a nonidentity deck transport, the
transported marked endpoints are exactly the receiving endpoints. -/
theorem endpoints_eq_of_nonidentity_deck_contact (P : MarkedPolygonFamily A D x)
    {q r : FanFace P} {u : faceDomain P q} {v : faceDomain P r}
    (hu : u.val ∈ openSpoke (baseLeft q.2) (baseRight q.2))
    (hv : v.val ∈ openSpoke (baseLeft r.2) (baseRight r.2))
    (g : X.group) (hg : g ≠ 1) (hdeck : (g : ℍ ≃ᵢ ℍ).symm u.val = v.val) :
    (((g : ℍ ≃ᵢ ℍ).symm (baseLeft q.2) = baseLeft r.2) ∧
      ((g : ℍ ≃ᵢ ℍ).symm (baseRight q.2) = baseRight r.2)) ∨
    (((g : ℍ ≃ᵢ ℍ).symm (baseLeft q.2) = baseRight r.2) ∧
      ((g : ℍ ≃ᵢ ℍ).symm (baseRight q.2) = baseLeft r.2)) := by
  let e := (g : ℍ ≃ᵢ ℍ).symm
  obtain ⟨⟨hpE, hqE⟩, ⟨hrE, hsE⟩⟩ := base_endpoints_mem_paired_overlaps P hu hv g hdeck
  obtain ⟨hp, hq, hpq, hg₁⟩ := base_marks P q
  obtain ⟨hr, hs, hrs, hg₂⟩ := base_marks P r
  have hpair := P.pairedMarks g
  have hp' : e (baseLeft q.2) ∈ P.marks ∩ cellOverlap X.group x g⁻¹ :=
    hpair ▸ mem_image_of_mem e ⟨hp, hpE⟩
  have hq' : e (baseRight q.2) ∈ P.marks ∩ cellOverlap X.group x g⁻¹ :=
    hpair ▸ mem_image_of_mem e ⟨hq, hqE⟩
  have hopen : e '' openSpoke (baseLeft q.2) (baseRight q.2) =
      openSpoke (e (baseLeft q.2)) (e (baseRight q.2)) :=
    paired_open_spoke X x g hg hpE hqE hpq
  have hw : v.val ∈ openSpoke (e (baseLeft q.2)) (e (baseRight q.2)) :=
    hopen ▸ ⟨u.val, hu, hdeck⟩
  exact endpoints_eq_of_common_overlap X x g⁻¹ (fun h => hg (inv_eq_one.mp h))
    hp' hq' ⟨hr, hrE⟩ ⟨hs, hsE⟩ (e.injective.ne hpq) hrs
    (paired_openSpoke_disjoint_marks g hg hpq hpE hqE hpair hg₁) hg₂ hw hv

end Bolza.PaperSkeleton.BersDraft.CutMeshPairedBaseEndpoints
