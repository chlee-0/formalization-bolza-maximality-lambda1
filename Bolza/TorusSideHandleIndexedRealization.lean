/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.TorusSideHandleIndexedPartition
public import Bolza.TorusTwoHoledCutIndexedMesh
public import Bolza.TorusSideHandleRelativeMap
public import Bolza.TorusSideHandleSlotOrientation
import Bolza.TorusSideHandleFaceCover

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.TorusSideHandleIndexedRealization

open Set Topology PaperSkeleton.Model PaperSkeleton.Geodesics
open PaperSkeleton.BersDraft.CutMeshBase PaperSkeleton.BersDraft.CutMeshCellRealization
open PaperSkeleton.BersDraft.CutTopologyTriangleProjection
open TorusTwoHoledCutIndexedCore TorusTwoHoledCutIndexedMesh
open TorusSideHandleRelativeMap TorusSideHandleFaceRamps TorusSideHandleSignedSlots
open TorusSideHandleSlotOrientation TorusSideHandleFaceCover TorusSideHandleIndexedPartition

/-- Orient the actual triangles so that the two attaching directions
at each interior edge cancel. -/
def IndexedFaceOrientationInput (n : ℕ) : Prop :=
  ∀ (X : GenusTwo) (c : Fin n → SimpleGeodesic X.val) {A : Collars c}
    {D : Core A} {k : Fin D.count} (T : RealizedPiece D k),
    ∃ sense : Fin T.f → ℤ, (∀ q, sense q ^ 2 = 1) ∧
      ∀ a ∉ T.mesh.boundaryEdges, ∀ p q : Fin T.f × Fin 3,
        p ∈ edgeSlots T.mesh.faceEdge a → q ∈ edgeSlots T.mesh.faceEdge a → p ≠ q →
        faceSlotSign T.cells sense p + faceSlotSign T.cells sense q = 0

private theorem core_of_one_bank {X : Surface} {U C : Set X.carrier} {v e f b : ℕ}
    (hc : IsCompact C) (hsub : C ⊆ U) (K : CWComplex (univ : Set ↥C))
    (M : SurfaceMesh v e f b) (R : CellRealization K M) (hb : b = 1)
    (heuler : (v : ℤ) - e + f = -1) (hdim : ∀ d, IsEmpty (K.cell (d + 3)))
    (hcorner : ∀ a : Fin v, ∃ p : Fin f × Fin 3, M.corner p.1 p.2 = a)
    (hfront : ∀ z ∈ frontier C, ∃ a ∈ M.boundaryEdges, ∃ t : EdgeDomain, (R.edgeMap a t).val = z)
    (O : SlotOrientation M) (sense : Fin f → ℤ) (hsense : ∀ q, sense q ^ 2 = 1)
    (hdir : ∀ p, O.sign p = faceSlotSign R sense p) :
    ∃ (S : SingleCuffCore X U) (O : SlotOrientation S.mesh) (direction : Fin S.f → ℤ),
      (∀ q, direction q ≠ 0) ∧
      ∀ q i, O.sign (q, i) = direction q * attachingDirection (S.realized.edgeParameter q i) := by
  subst b
  refine ⟨⟨C, hc, hsub, K, v, e, f, M, R, heuler, hdim, hcorner, hfront⟩, O, sense, ?_, ?_⟩
  · intro q hz
    have h := hsense q
    simp [hz] at h
  · exact fun q i => hdir (q, i)

/-- The indexed collar and mesh supply the realized one-bank core
used by the relative winding construction. -/
theorem exists_oriented_core {X : GenusTwo} {ξ : SimpleGeodesic X.val}
    {A : Collars (fun _ : Fin 1 => ξ)} {D : Core A} {k : Fin D.count}
    (T : RealizedPiece D k) (hsep : ¬ IsPreconnected (range ξ.path)ᶜ)
    {U : Set X.val.carrier} (hsub : D.piece k ⊆ U) (heuler : (T.v : ℤ) - T.e + T.f = -1)
    (horient : IndexedFaceOrientationInput 1) :
    ∃ (S : SingleCuffCore X.val U) (O : SlotOrientation S.mesh) (direction : Fin S.f → ℤ),
      (∀ q, direction q ≠ 0) ∧
      ∀ q i, O.sign (q, i) = direction q * attachingDirection (S.realized.edgeParameter q i) := by
  have hfront : frontier (D.piece k) = ⋃ q : {q : Fin 1 × Bool // D.incident q = k}, bank A q.val := by
    rw [frontier, (D.pieceCompact k).isClosed.closure_eq, D.pieceBoundary]
  have hcover := frontier_cover_of_labelled_banks T.cells
    (fun q : {q : Fin 1 × Bool // D.incident q = k} => bank A q.val) T.cuffLabel hfront T.cuffTrace
  have hcorner := corners_of_angle_sums T.mesh (fun q => (T.patch q).angle) T.vertexAngle
  obtain ⟨sense, hsense, hpaired⟩ := horient X (fun _ : Fin 1 => ξ) T
  obtain ⟨O, hdir⟩ := exists_slotOrientation_of_paired_slots T.cells sense hsense hpaired
  exact core_of_one_bank (D.pieceCompact k) hsub T.cw T.mesh T.cells (boundaryCount_eq_one D hsep k)
    heuler T.dimension hcorner hcover O sense hsense hdir

end Bolza.TorusSideHandleIndexedRealization
