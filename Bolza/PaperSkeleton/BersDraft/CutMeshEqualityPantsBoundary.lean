/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutMeshSideData

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsBoundary

open Set Topology Model Geodesics Theta
open CutMeshBase CutMeshCellRealization CutMeshSideData
open CutTopologyCuffCylinder CutTopologyCutCore CutTopologyCWInputs

variable {X : Surface} {c : Fin 3 → SimpleGeodesic X} {A : CuffCollars c}
variable {C : CutCore A} {k : Fin C.count} {K : PieceCW C k}

theorem boundary_edges_cover (T : SideMeshData C k K) :
    {x | ∃ a ∈ T.mesh.boundaryEdges, ∃ t : EdgeDomain, (T.cells.edgeMap a t).val = x} =
      C.piece k \ C.interior k := by
  rw [C.piece_sdiff_interior k]
  ext x
  constructor
  · rintro ⟨a, ha, t, rfl⟩
    obtain ⟨i, j, rfl⟩ := (T.mesh.boundaryCover a).mp ha
    apply mem_iUnion.mpr
    refine ⟨T.cuffLabel i, ?_⟩
    rw [← T.cuffTrace i]
    exact mem_iUnion.mpr ⟨j, mem_range_self t⟩
  · intro hx
    obtain ⟨q, hq⟩ := mem_iUnion.mp hx
    obtain ⟨i, rfl⟩ := T.cuffLabel.surjective q
    rw [← T.cuffTrace i] at hq
    obtain ⟨j, hj⟩ := mem_iUnion.mp hq
    obtain ⟨t, ht⟩ := hj
    exact ⟨(T.mesh.cycle i).edge j, (T.mesh.boundaryCover _).mpr ⟨i, j, rfl⟩, t, ht⟩

theorem mem_interior_iff (T : SideMeshData C k K) (x : C.piece k) :
    (x : X.carrier) ∈ C.interior k ↔
      ¬ (∃ a ∈ T.mesh.boundaryEdges, ∃ t : EdgeDomain, T.cells.edgeMap a t = x) := by
  have hboundary :
      (∃ a ∈ T.mesh.boundaryEdges, ∃ t : EdgeDomain, T.cells.edgeMap a t = x) ↔
      (x : X.carrier) ∈ C.piece k \ C.interior k := by
    rw [← boundary_edges_cover T]
    simp only [mem_setOf_eq, Subtype.ext_iff]
  rw [hboundary]
  simp only [Set.mem_sdiff, x.property, true_and, not_not]

/-- A compact comparison that takes the mesh boundary to the model
boundary restricts to a comparison of the open components. -/
def restrict_pants_homeomorph (T : SideMeshData C k K) (E : C.piece k ≃ₜ pantsRegion)
    (hBoundary : ∀ x : C.piece k,
      (∃ a ∈ T.mesh.boundaryEdges, ∃ t : EdgeDomain, T.cells.edgeMap a t = x) ↔
        (E x).val ∉ interior pantsRegion) :
    C.interior k ≃ₜ interior pantsRegion := by
  have hsub : C.interior k ⊆ C.piece k := fun _ hx => hx.1
  have h : ∀ x : C.piece k, (E x).val ∈ interior pantsRegion ↔ x.val ∈ C.interior k := by
    intro x
    rw [mem_interior_iff T, hBoundary, not_not]
  exact {
    toFun := fun x => ⟨E (inclusion hsub x), (h _).mpr x.property⟩
    invFun := fun y => ⟨E.symm (inclusion interior_subset y),
      (h _).mp (by rw [E.apply_symm_apply]; exact y.property)⟩
    left_inv := fun x => Subtype.ext (congrArg (fun z : C.piece k => z.val)
      (E.symm_apply_apply (inclusion hsub x)))
    right_inv := fun y => Subtype.ext (congrArg (fun z : pantsRegion => z.val)
      (E.apply_symm_apply (inclusion interior_subset y)))
    continuous_toFun := (continuous_subtypeVal.comp
      (E.continuous.comp (continuous_inclusion hsub))).subtype_mk _
    continuous_invFun := (continuous_subtypeVal.comp
      (E.symm.continuous.comp (continuous_inclusion interior_subset))).subtype_mk _ }

end Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsBoundary
