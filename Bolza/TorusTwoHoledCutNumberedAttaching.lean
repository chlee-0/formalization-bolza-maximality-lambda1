/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.TorusTwoHoledCutSimplexLabels
public import Bolza.TorusTwoHoledCutEdgeParameters

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.TorusTwoHoledCutNumberedAttaching

open Set Topology Convexity
open PaperSkeleton.BersDraft.CutMeshCellRealization
open TorusTwoHoledCutSimplexLabels TorusTwoHoledCutEdgeParameters

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] {f : ℕ}
variable {face : Fin f → C(FaceDomain, Y)}

/-- The literal attaching parameters of the numbered closed edges. -/
structure Attaching (N : Numbering face) where
  parameter : Slot f → EdgeDomain ≃ₜ EdgeDomain
  faceSide : ∀ (p : Slot f) t, slotMap face p t = edgeMap N (faceEdge N p) (parameter p t)
  edgeInjective : ∀ a, Function.Injective (edgeMap N a)

theorem exists_attaching (N : Numbering face) (hinj : ∀ q, Function.Injective (face q)) :
    Nonempty (Attaching N) := by
  have hEdge (a : Fin N.e) : Function.Injective (edgeMap N a) := slotMap_injective face hinj _
  have hParam (p : Slot f) :
      ∃ E : EdgeDomain ≃ₜ EdgeDomain, ∀ t, slotMap face p t = edgeMap N (faceEdge N p) (E t) :=
    exists_edge_parameter (slotMap face p) (edgeMap N (faceEdge N p)) (slotMap_injective face hinj p)
      (hEdge (faceEdge N p)) (edgeMap_open_image N p).symm
  exact ⟨⟨fun p => (hParam p).choose, fun p => (hParam p).choose_spec, hEdge⟩⟩

/-- The endpoint pair of a common edge is the same in every occurrence,
including slots traversed in the reverse order. -/
theorem face_joins (N : Numbering face) (B : Attaching N) (q : Fin f) (i : Fin 3) :
    ends N (faceEdge N (q, i)) = s(corner N q i, corner N q (i + 1)) := by
  have he := endpoints_eq_of_parameter (slotMap face (q, i)) (edgeMap N (faceEdge N (q, i)))
    (B.parameter (q, i)) (B.faceSide (q, i))
  rw [slotMap_vertex, slotMap_vertex, edgeMap_vertex, edgeMap_vertex] at he
  have h0 : sideCorner i (0 : Fin 2) = i := by simp [sideCorner]
  have h1 : sideCorner i (1 : Fin 2) = i + 1 := by simp [sideCorner]
  rw [h0, h1, ← corner_point N q i, ← corner_point N q (i + 1)] at he
  apply Sym2.map.injective (f := vertexPoint N) (vertexPoint_injective N)
  simpa only [ends, Sym2.map_mk] using he.symm

end Bolza.TorusTwoHoledCutNumberedAttaching
