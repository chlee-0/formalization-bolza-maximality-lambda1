/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.TorusSideHandleIndexedRealization
public import Bolza.TorusTwoHoledCutCappedSlotLabels
import Bolza.TorusTwoHoledCutDartEndpoints
public import Bolza.TorusTwoHoledCutOrientedSlots

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.TorusTwoHoledCutInteriorDartOrientation

open PaperSkeleton.Model PaperSkeleton.Geodesics Topology
open PaperSkeleton.BersDraft.CutMeshBase PaperSkeleton.BersDraft.CutMeshCellRealization
open TorusTwoHoledCutCappedParity TorusTwoHoledCutCappedSlotLabels
open TorusTwoHoledCutOrientedSlots TorusTwoHoledCutDartEndpoints TorusTwoHoledCutDirectedEndpoints
open TorusTwoHoledCutIndexedCore TorusTwoHoledCutIndexedMesh
open TorusSideHandleIndexedRealization TorusSideHandleSlotOrientation

variable {v e f b : ℕ} {M : SurfaceMesh v e f b}

private theorem interior_slot (O : OrientedSlots M) (p : Fin e × Bool)
    (hp : p.1 ∉ M.boundaryEdges) :
    ∃ (q : Fin f) (i : Fin 3), O.slot p = Sum.inl (q, i) ∧ M.faceEdge q i = p.1 := by
  cases he : O.slot p with
  | inl t =>
    rcases t with ⟨q, i⟩
    have h := O.slotEdge p
    rw [he] at h
    exact ⟨q, i, rfl, h.symm⟩
  | inr t =>
    rcases t with ⟨q, i⟩
    have h := O.slotEdge p
    rw [he] at h
    exact (hp ((M.boundaryCover _).mpr ⟨q, i, h.symm⟩)).elim

private theorem reversal_ne (p : Fin e × Bool) : edgeReversal e p ≠ p := by
  rcases p with ⟨a, d⟩
  intro h
  have hh : (!d) = d := congrArg Prod.snd h
  cases d <;> cases hh

variable {Y : Type} [TopologicalSpace Y] {K : CWComplex (Set.univ : Set Y)}

theorem reverseHead_of_paired_slots (R : CellRealization K M) (O : OrientedSlots M)
    (sense : Fin f → ℤ) (hsense : ∀ q, sense q ^ 2 = 1)
    (hface : ∀ q, O.facePositive q = if sense q = 1 then true else false)
    (hpaired : ∀ a ∉ M.boundaryEdges, ∀ p q : Fin f × Fin 3,
      p ∈ edgeSlots M.faceEdge a → q ∈ edgeSlots M.faceEdge a → p ≠ q →
      faceSlotSign R sense p + faceSlotSign R sense q = 0)
    (p : Fin e × Bool) (hp : p.1 ∉ M.boundaryEdges) :
    tail O (edgeReversal e p) = tail O (faceNext O p) := by
  obtain ⟨q, i, hq, ha⟩ := interior_slot O p hp
  obtain ⟨r, j, hr, hb⟩ := interior_slot O (edgeReversal e p) hp
  change M.faceEdge r j = p.1 at hb
  have hn : (q, i) ≠ (r, j) := by
    intro h
    apply reversal_ne p
    apply O.slot.injective
    rw [hr, hq, h]
  have hsum := hpaired p.1 hp (q, i) (r, j)
    ((mem_edgeSlots M.faceEdge p.1 _).mpr ha) ((mem_edgeSlots M.faceEdge p.1 _).mpr hb) hn
  have he := endpoints_of_opposite (sense q) (sense r) (hsense q) (hsense r)
    (R.edgeParameter q i) (R.edgeParameter r j) hsum
  rw [face_dart_tail R O sense hface hr, face_dart_head R O sense hface hq, ha, hb, he]

variable {n : ℕ} {S : GenusTwo} {c : Fin n → SimpleGeodesic S.val} {A : Collars c}
variable {D : Core A} {k : Fin D.count}

/-- The shared indexed orientation gives the opposite-head rule at all
interior edges. This keeps each cap direction available for the boundary proof. -/
theorem exists_oriented_slots_of_input (horient : IndexedFaceOrientationInput n)
    (T : RealizedPiece D k) (cap : Fin (boundaryCount D.incident k) → Bool) :
    ∃ O : OrientedSlots T.mesh, O.capPositive = cap ∧
      ∀ p : Fin T.e × Bool, p.1 ∉ T.mesh.boundaryEdges →
        tail O (edgeReversal T.e p) = tail O (faceNext O p) := by
  obtain ⟨sense, hsq, hpaired⟩ := horient S c T
  obtain ⟨E, hE⟩ := exists_labelled_slots T.mesh
  let O : OrientedSlots T.mesh :=
    ⟨E, hE, fun q => if sense q = 1 then true else false, cap⟩
  exact ⟨O, rfl, reverseHead_of_paired_slots T.cells O sense hsq (fun _ => rfl) hpaired⟩

end Bolza.TorusTwoHoledCutInteriorDartOrientation
