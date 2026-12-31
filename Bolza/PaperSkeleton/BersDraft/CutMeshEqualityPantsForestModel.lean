/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsForestCuffs
public import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsPlanarComparison
public import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsBoundary

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsForestModel

open Set Topology Model Geodesics
open PaperSkeleton.Theta (pantsRegion)
open HyperbolicPants.PlanarPants
open CutMeshBase CutMeshCellRealization CutMeshSideData CutMeshDualTree
open CutMeshEqualityPantsZip CutMeshEqualityPantsForestCuffs CutMeshEqualityPantsPlanarComparison
open CutMeshEqualityPantsBoundary CutMeshEqualityPantsModelBoundary
open CutTopologyCuffCylinder CutTopologyCutCore CutTopologyCWInputs CutTopologyTruncation

variable {X : Surface} {c : Fin 3 → SimpleGeodesic X} {A : CuffCollars c}
variable {C : CutCore A} {k : Fin C.count} {K : PieceCW C k}

private theorem edge_exists_cuff (T : SideMeshData C k K) (x : C.piece k) :
    (∃ a ∈ T.mesh.boundaryEdges, ∃ t : EdgeDomain, T.cells.edgeMap a t = x) ↔
      ∃ i, x.val ∈ boundary A (T.cuffLabel i).val := by
  constructor
  · rintro ⟨a, ha, t, rfl⟩
    obtain ⟨i, j, rfl⟩ := (T.mesh.boundaryCover a).mp ha
    refine ⟨i, ?_⟩
    rw [← T.cuffTrace i]
    exact mem_iUnion.mpr ⟨j, mem_range_self t⟩
  · rintro ⟨i, hi⟩
    rw [← T.cuffTrace i] at hi
    obtain ⟨j, hj⟩ := mem_iUnion.mp hi
    obtain ⟨t, ht⟩ := hj
    exact ⟨(T.mesh.cycle i).edge j, (T.mesh.boundaryCover _).mpr ⟨i, j, rfl⟩, t, Subtype.ext ht⟩

/-- The comparison consumes a labelled two-bank normalization of the
forest sewing. Its boundary statement is about the original mesh cycles. -/
theorem interior_pants_of_forest_banks (T : SideMeshData C k K)
    {removed : Finset (Fin T.e)} (D : DualTree T.mesh Finset.univ removed)
    (label : Fin (C.boundaryCount k) ≃ Fin 3)
    (left right : upper → ForestZip T.cells removed)
    (hleft : IsClosedEmbedding left) (hright : IsClosedEmbedding right)
    (hcover : range left ∪ range right = univ)
    (hcross : ∀ p q, left p = right q ↔ p = q ∧ p.val.2 = 0)
    (hcuff : ∀ i, zippedCuff T removed i =
      left '' (upperIn ⁻¹' modelCuff (label i)) ∪ right '' (lowerIn ⁻¹' modelCuff (label i))) :
    Nonempty (C.interior k ≃ₜ interior pantsRegion) := by
  obtain ⟨E, hE⟩ := exists_forest_cuff_homeomorph T D
  obtain ⟨G, _, _, hG⟩ := exists_planar_comparison left right hleft hright hcover hcross
  let H := E.symm.trans G
  refine ⟨restrict_pants_homeomorph T H ?_⟩
  intro x
  rw [edge_exists_cuff T x, not_mem_interior_iff_model_cuff]
  have heach (i : Fin (C.boundaryCount k)) :
      x.val ∈ boundary A (T.cuffLabel i).val ↔ H x ∈ modelCuff (label i) := by
    have hleft' : x.val ∈ boundary A (T.cuffLabel i).val ↔ E.symm x ∈ zippedCuff T removed i := by
      constructor
      · intro hx
        have hx' : x ∈ E '' zippedCuff T removed i := by rw [hE]; exact hx
        obtain ⟨z, hz, rfl⟩ := hx'
        rwa [E.symm_apply_apply]
      · intro hx
        have hm : x ∈ E '' zippedCuff T removed i := ⟨E.symm x, hx, E.apply_symm_apply x⟩
        rw [hE] at hm
        exact hm
    have hright' : E.symm x ∈ zippedCuff T removed i ↔ H x ∈ modelCuff (label i) := by
      have he : G '' zippedCuff T removed i = modelCuff (label i) := by
        rw [hcuff]
        exact hG (label i)
      constructor
      · intro hx
        rw [← he]
        exact ⟨E.symm x, hx, rfl⟩
      · intro hx
        rw [← he] at hx
        obtain ⟨z, hz, hzG⟩ := hx
        have hz' : z = E.symm x := G.injective hzG
        exact hz' ▸ hz
    exact hleft'.trans hright'
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨label i, (heach i).mp hi⟩
  · rintro ⟨i, hi⟩
    obtain ⟨j, rfl⟩ := label.surjective i
    exact ⟨j, (heach j).mpr hi⟩

end Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsForestModel
