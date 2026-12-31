/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.TorusSideHandleIndexedRealization
import Bolza.PaperSkeleton.BersDraft.CutMeshExistSingleCutFaceOrientation
import Bolza.TorusSideHandleIndexedEuler
import all Bolza.TorusSideHandleIndexedRealization
import Bolza.TorusSideHandleFaceCover

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshExistOrientedSingleCut

open Set Topology Model Geodesics
open CutMeshExistSingleCutFaceOrientation
open TorusTwoHoledCutIndexedCore TorusTwoHoledCutIndexedMesh
open TorusSideHandleRelativeMap TorusSideHandleSignedSlots TorusSideHandleFaceRamps
open TorusSideHandleIndexedEuler TorusSideHandleIndexedPartition
open TorusSideHandleSlotOrientation TorusSideHandleFaceCover
open TorusSideHandleIndexedRealization (core_of_one_bank)

/-- The one-bank winding construction uses the face orientations of
the actual single-cut triangulation on the side containing the point. -/
theorem orientedSingleCuffMeshInput (X : GenusTwo) (ξ : SimpleGeodesic X.val)
    (hsep : ¬ IsPreconnected (range ξ.path)ᶜ) (x : X.val.carrier) (hx : x ∈ (range ξ.path)ᶜ) :
    ∃ (S : SingleCuffCore X.val (connectedComponentIn (range ξ.path)ᶜ x))
      (O : SlotOrientation S.mesh) (direction : Fin S.f → ℤ),
      (∀ q, direction q ≠ 0) ∧
      ∀ q i, O.sign (q, i) = direction q * attachingDirection (S.realized.edgeParameter q i) := by
  classical
  obtain ⟨A, D, hD⟩ := exists_singleCut_faceOrientation X ξ
  let T (k : Fin D.count) : RealizedPiece D k := (hD k).choose
  obtain ⟨k, hk⟩ := exists_piece_subset_side D hx
  have heuler := mesh_euler_eq_neg_one D hsep T k
  obtain ⟨sense, hsq, hpaired⟩ := (hD k).choose_spec
  let W := T k
  have hfront : frontier (D.piece k) = ⋃ q : {q : Fin 1 × Bool // D.incident q = k}, bank A q.val := by
    rw [frontier, (D.pieceCompact k).isClosed.closure_eq, D.pieceBoundary]
  have hcover := frontier_cover_of_labelled_banks W.cells
    (fun q : {q : Fin 1 × Bool // D.incident q = k} => bank A q.val) W.cuffLabel hfront W.cuffTrace
  have hcorner := corners_of_angle_sums W.mesh (fun q => (W.patch q).angle) W.vertexAngle
  obtain ⟨O, hdir⟩ := exists_slotOrientation_of_paired_slots W.cells sense hsq
    (fun a ha p q hp hq hne => hpaired a ha p q hp hq hne)
  exact core_of_one_bank (D.pieceCompact k) hk W.cw W.mesh W.cells
    (boundaryCount_eq_one D hsep k) heuler W.dimension hcorner hcover O sense hsq hdir

end Bolza.PaperSkeleton.BersDraft.CutMeshExistOrientedSingleCut
