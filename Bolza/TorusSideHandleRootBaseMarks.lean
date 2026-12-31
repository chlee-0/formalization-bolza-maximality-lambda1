/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.TorusSideHandleClippedBaseData
import Bolza.PaperSkeleton.Straightening.Simplicity
import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsNativeEdgeSupport

@[expose] public section
set_option autoImplicit false

namespace Bolza.TorusSideHandleRootBaseMarks

open Set PaperSkeleton.Model PaperSkeleton.Geodesics PaperSkeleton.BersDraft
open PaperSkeleton.Straightening.Simplicity (projection_eq_iff_deck)
open CutMeshFanBases CutMeshTriangleBoundary CutMeshEqualityPantsNativeEdgeSupport
open ThinPartBisectorMeasure
open TorusTwoHoledCutMarkedClipping TorusTwoHoledCutClippedTriangles TorusSideHandleClippedBaseData
open scoped UpperHalfPlane

variable {X : Surface} {n : ℕ} {c : Fin n → SimpleGeodesic X} {o : ℍ}

/-- Pairing the marked overlaps excludes projected marks from
the open part of every coarse base. -/
theorem projected_mark_avoids_open_base (P : MarkedClipping c o) {q : Face P}
    {u v : ℍ} (hu : u ∈ P.marks) (hv : v ∈ openSpoke (baseLeft q.2) (baseRight q.2)) :
    X.projection u ≠ X.projection v := by
  intro he
  obtain ⟨g, hgv⟩ := (projection_eq_iff_deck X v u).mp he.symm
  have hvCell := clipped_base_mem_cell P q (openSpoke_subset_spoke _ _ hv)
  have huO : u ∈ cellOverlap X.group o g := ⟨P.marksInCell hu, v, hvCell, hgv⟩
  have hgu : (g : ℍ ≃ᵢ ℍ).symm u = v :=
    (congrArg (g : ℍ ≃ᵢ ℍ).symm hgv).symm.trans ((g : ℍ ≃ᵢ ℍ).symm_apply_apply v)
  have hV : v ∈ ((g : ℍ ≃ᵢ ℍ).symm '' (P.marks ∩ cellOverlap X.group o g)) :=
    ⟨u, ⟨hu, huO⟩, hgu⟩
  rw [P.pairedMarks g] at hV
  exact Set.disjoint_left.mp (clipped_base_marks P q).2.2.2 hV.1 hv

end Bolza.TorusSideHandleRootBaseMarks
