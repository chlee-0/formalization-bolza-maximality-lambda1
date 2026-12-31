/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.TorusSideHandleFaceLiftData
public import Bolza.TorusSideHandleSlotTriangles

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.TorusSideHandleRealizedDevelopment

open Set Topology PaperSkeleton.Model PaperSkeleton.Geodesics
open PaperSkeleton.BersDraft.CutMeshBase PaperSkeleton.BersDraft.CutMeshCellRealization
open PaperSkeleton.BersDraft.CutMeshDualTree
open ThinPartFanTriangles
open TorusTwoHoledCutIndexedCore TorusTwoHoledCutIndexedMesh
open TorusSideHandleFaceLiftData TorusSideHandleSlotDevelopment TorusSideHandleSlotTriangles
open TorusSideHandlePatchDisjoint TorusSideHandlePairedDevelopment TorusSideHandleSlotOrientation
open TorusSideHandleTreeSigns TorusSideHandleTreeSignRatio
open scoped UpperHalfPlane

variable {X : Surface} {n : ℕ} {c : Fin n → SimpleGeodesic X} {A : Collars c}
variable {D : Core A} {k : Fin D.count} {T : RealizedPiece D k}

private theorem disjoint_slot_interiors (F : NativeFaceLifts T) {left right : Fin T.f × Fin 3}
    (hne : left ≠ right) {x y : ℍ}
    (P : SlotDevelopment X (T.cells.edgeParameter left.1 left.2) (F.vertices left.1) left.2 x y)
    (Q : SlotDevelopment X (T.cells.edgeParameter right.1 right.2) (F.vertices right.1) right.2 x y) :
    Disjoint (interior (triangle x y P.apex)) (interior (triangle x y Q.apex)) := by
  obtain ⟨p, i⟩ := left
  obtain ⟨q, j⟩ := right
  rw [slot_interior_eq_developed P (T.patch p) (F.nondegenerate p) (F.triangleTrace p),
    slot_interior_eq_developed Q (T.patch q) (F.nondegenerate q) (F.triangleTrace q)]
  by_cases hpq : p = q
  · subst q
    have hij : i ≠ j := fun h => hne (congrArg (fun l : Fin 3 => (p, l)) h)
    exact disjoint_developedInteriors_of_ne (T.patch p) (slot_motions_ne P Q (F.nondegenerate p) hij)
  · exact disjoint_developedInteriors_of_aedisjoint (T.patch p) (T.patch q)
      P.motion Q.motion (T.faceDisjoint hpq)

/-- Literal agreement of the lifted attaching maps develops the two
actual slots onto a common edge. The indexed mesh supplies disjointness
of their open triangles, including when both slots are on one face. -/
theorem exists_paired_development (F : NativeFaceLifts T) (p q : Fin T.f × Fin 3)
    (hp : T.mesh.faceEdge p.1 p.2 ∉ T.mesh.boundaryEdges)
    (hlabel : T.mesh.faceEdge p.1 p.2 = T.mesh.faceEdge q.1 q.2) (hne : p ≠ q) :
    Nonempty (PairedDevelopment X T.cells F.vertices p q) := by
  obtain ⟨x, y, ⟨P⟩, ⟨Q⟩⟩ := F.exists_common_edge p q hp hlabel
  exact ⟨⟨x, y, P, Q, disjoint_slot_interiors F hne P Q⟩⟩

/-- The signs come directly from the ordered native triangles. All
interior slots cancel, with no sign choices required along the tree. -/
theorem face_orientation (F : NativeFaceLifts T) :
    ∃ sense : Fin T.f → ℤ, (∀ q, sense q ^ 2 = 1) ∧
      ∀ a ∉ T.mesh.boundaryEdges, CancelsAt T.cells sense a := by
  refine ⟨faceSign F.vertices, faceSign_sq F.vertices, ?_⟩
  intro a ha p q hp hq hpq
  have hpa := (mem_edgeSlots _ _ _).mp hp
  have hlabel := hpa.trans ((mem_edgeSlots _ _ _).mp hq).symm
  obtain ⟨P⟩ := exists_paired_development F p q (hpa.symm ▸ ha) hlabel hpq
  exact P.cancel (F.nondegenerate p.1) (F.nondegenerate q.1)

/-- The native face lifts certify the fixed tree signs on any interior
edge of the given indexed piece. -/
theorem cancelsAt_treeSigns (F : NativeFaceLifts T) {edges : Finset (Fin T.e)}
    (tree : DualTree T.mesh Finset.univ edges) (a : Fin T.e) (ha : a ∉ T.mesh.boundaryEdges) :
    CancelsAt T.cells (treeSigns T.cells tree) a := by
  obtain ⟨s, hsq, hs⟩ := face_orientation F
  exact cancelsAt_treeSigns_of_compatible T.cells tree s hsq
    (fun d hd => hs d (tree.not_boundary d hd)) a (hs a ha)

end Bolza.TorusSideHandleRealizedDevelopment
