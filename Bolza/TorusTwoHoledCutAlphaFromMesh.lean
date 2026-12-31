/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.TorusTwoHoledCutAlpha
public import Bolza.TorusTwoHoledCutSingleMesh
public import Bolza.TorusTwoHoledCutNonseparatingCore
public import Bolza.TorusTwoHoledCutTwoBankWinding
import Bolza.TorusSideHandleRealizedDevelopment
import Bolza.TorusSideHandleWinding
import Bolza.TorusSideHandleFaceCover

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.TorusTwoHoledCutAlphaFromMesh

open Set Topology PaperSkeleton.Model PaperSkeleton.Geodesics
open TorusTwoHoledCutAlpha TorusTwoHoledGeomMinimum
open TorusTwoHoledCutIndexedCore TorusTwoHoledCutSingleMesh TorusTwoHoledCutNonseparatingCore
open TorusTwoHoledCutTwoBankWinding
open TorusSideHandleFaceCover TorusSideHandleRealizedDevelopment TorusSideHandleWinding

/-- An embedded handle loop on the realized nonseparating cut is detected
in the original surface by a circle map that vanishes on the old cuff. -/
theorem singleCutHandleLoop : SingleCutHandleLoop := by
  intro S ξ h
  obtain ⟨A, D, hD⟩ := exists_single_cut_mesh_with_face_lifts S ξ
  let k := D.incident (0, false)
  obtain ⟨T, ⟨L⟩⟩ := hD k
  obtain ⟨hb, heuler, hsub⟩ := nonseparating_piece_data D h T
  have hf : frontier (D.piece k) = ⋃ q : {q : Fin 1 × Bool // D.incident q = k}, bank A q.val := by
    rw [frontier, (D.pieceCompact k).isClosed.closure_eq, D.pieceBoundary]
  have hfront := frontier_cover_of_labelled_banks T.cells
    (fun q : {q : Fin 1 × Bool // D.incident q = k} => bank A q.val) T.cuffLabel hf T.cuffTrace
  have hcorner := corners_of_angle_sums T.mesh (fun q => (T.patch q).angle) T.vertexAngle
  have hcover := face_cover_of_dimension_and_corners T.cells T.dimension hcorner
  obtain ⟨sense, hsense, hpaired⟩ := face_orientation L
  obtain ⟨x, p, F, Q, hp, hi, hF, hQ, hdegree⟩ :=
    exists_winding_on_two_bank_mesh T.cells hb heuler (D.pieceCompact k).isClosed hfront
      hcover sense hsense hpaired
  have hξ (t : unitInterval) : F (ξ.path t) = 0 :=
    hF _ fun ht => (hsub ht) (mem_range_self t)
  obtain ⟨he, hn⟩ := essential_nonperipheral_of_unit_winding p ξ.path F Q hQ hdegree hξ
  exact ⟨x, p, he, hi, Set.disjoint_left.mpr (fun z hz => hsub (hp hz)), hn⟩

theorem alphaFamilyNonempty : AlphaFamilyNonempty :=
  alphaFamilyNonempty_of_upstream singleCutHandleLoop

end Bolza.TorusTwoHoledCutAlphaFromMesh
