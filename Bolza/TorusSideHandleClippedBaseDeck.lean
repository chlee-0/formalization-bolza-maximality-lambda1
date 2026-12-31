/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.TorusSideHandleClippedBaseData
import Bolza.PaperSkeleton.BersDraft.CutMeshOverlapBaseMatch

@[expose] public section
set_option autoImplicit false

namespace Bolza.TorusSideHandleClippedBaseDeck

open Set PaperSkeleton.Model PaperSkeleton.Geodesics
open PaperSkeleton.BersDraft
open ThinPartNativeDirichlet
open CutMeshFanBases CutMeshOverlapSpoke CutMeshOverlapBaseMatch CutMeshTriangleBoundary
open CutTopologyMarkedEdgePairing
open ThinPartBisectorMeasure
open TorusTwoHoledCutMarkedClipping TorusTwoHoledCutClippedTriangles TorusSideHandleClippedBaseData
open scoped UpperHalfPlane

variable {X : Surface} {n : ℕ} {c : Fin n → SimpleGeodesic X} {o : ℍ}

/-- A nonidentity gluing identifies the marked endpoints of two bases
as soon as it identifies one point of their open segments. -/
theorem clipped_base_deck_endpoints (P : MarkedClipping c o) {q r : Face P} {u v : ℍ}
    (hu : u ∈ openSpoke (baseLeft q.2) (baseRight q.2))
    (hv : v ∈ openSpoke (baseLeft r.2) (baseRight r.2))
    (g : X.group) (hg : g ≠ 1) (hdeck : (g : ℍ ≃ᵢ ℍ).symm u = v) :
    (((g : ℍ ≃ᵢ ℍ).symm (baseLeft q.2) = baseLeft r.2) ∧
      ((g : ℍ ≃ᵢ ℍ).symm (baseRight q.2) = baseRight r.2)) ∨
    (((g : ℍ ≃ᵢ ℍ).symm (baseLeft q.2) = baseRight r.2) ∧
      ((g : ℍ ≃ᵢ ℍ).symm (baseRight q.2) = baseLeft r.2)) := by
  let e := (g : ℍ ≃ᵢ ℍ).symm
  obtain ⟨hp, hq, hpq, hg₁⟩ := clipped_base_marks P q
  obtain ⟨hr, hs, hrs, hg₂⟩ := clipped_base_marks P r
  have huv : (g : ℍ ≃ᵢ ℍ) v = u := by
    rw [← hdeck]
    exact (g : ℍ ≃ᵢ ℍ).apply_symm_apply u
  have huE : u ∈ cellOverlap X.group o g :=
    ⟨clipped_base_mem_cell P q (((openSpoke_eq_sdiff hpq).le hu).1), v,
      clipped_base_mem_cell P r (((openSpoke_eq_sdiff hrs).le hv).1),
      huv⟩
  have hvE : v ∈ cellOverlap X.group o g⁻¹ :=
    (cellOverlap_paired X.group o g) ▸ ⟨u, huE, hdeck⟩
  obtain ⟨hpE, hqE⟩ := endpoints_mem_overlap_of_open_contact
    (P.marksInCell hp) (P.marksInCell hq) hu huE
  obtain ⟨hrE, hsE⟩ := endpoints_mem_overlap_of_open_contact
    (P.marksInCell hr) (P.marksInCell hs) hv hvE
  have hpair := P.pairedMarks g
  have hp' : e (baseLeft q.2) ∈ P.marks ∩ cellOverlap X.group o g⁻¹ :=
    hpair ▸ mem_image_of_mem e ⟨hp, hpE⟩
  have hq' : e (baseRight q.2) ∈ P.marks ∩ cellOverlap X.group o g⁻¹ :=
    hpair ▸ mem_image_of_mem e ⟨hq, hqE⟩
  have hopen : e '' openSpoke (baseLeft q.2) (baseRight q.2) =
      openSpoke (e (baseLeft q.2)) (e (baseRight q.2)) :=
    paired_open_spoke X o g hg hpE hqE hpq
  have hw : v ∈ openSpoke (e (baseLeft q.2)) (e (baseRight q.2)) :=
    hopen.le ⟨u, hu, hdeck⟩
  exact endpoints_eq_of_common_overlap X o g⁻¹ (fun h => hg (inv_eq_one.mp h))
    hp' hq' ⟨hr, hrE⟩ ⟨hs, hsE⟩ (e.injective.ne hpq) hrs
    (paired_openSpoke_disjoint_marks g hg hpq hpE hqE hpair hg₁) hg₂ hw hv

end Bolza.TorusSideHandleClippedBaseDeck
