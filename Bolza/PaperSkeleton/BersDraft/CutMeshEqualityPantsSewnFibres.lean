/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsCellStrata
public import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsCoverage

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsSewnFibres

open Set Topology Function Convexity Model Geodesics
open CutMeshBase CutMeshCellRealization CutMeshSideData
open CutMeshEqualityPantsDisk CutMeshEqualityPantsCellStrata CutMeshEqualityPantsCoverage
open CutTopologyCuffCylinder CutTopologyCutCore CutTopologyCWInputs

variable {Y : Type} [TopologicalSpace Y] {v e f b : ℕ}
variable {K : CWComplex (univ : Set Y)} {M : SurfaceMesh v e f b}

abbrev interiorLabels (M : SurfaceMesh v e f b) : Finset (Fin e) :=
  Finset.univ \ M.boundaryEdges

private theorem same_boundary_slot {p q : Fin f × Fin 3}
    (he : M.faceEdge p.1 p.2 = M.faceEdge q.1 q.2)
    (hb : M.faceEdge p.1 p.2 ∈ M.boundaryEdges) : p = q := by
  let S := edgeSlots M.faceEdge (M.faceEdge p.1 p.2)
  have hc : S.card = 1 := by
    unfold S
    rw [M.slotCount, if_pos hb]
  have hp : p ∈ S := (mem_edgeSlots _ _ _).mpr rfl
  have hq : q ∈ S := (mem_edgeSlots _ _ _).mpr he.symm
  obtain ⟨r, hr⟩ := Finset.card_eq_one.mp hc
  rw [hr] at hp hq
  exact (Finset.mem_singleton.mp hp).trans (Finset.mem_singleton.mp hq).symm

theorem fully_sewn_side_eq (R : CellRealization K M) {p q : Fin f × Fin 3}
    {s t : EdgeDomain} (hs : s ∈ positiveWeights) (ht : t ∈ positiveWeights)
    (he : M.faceEdge p.1 p.2 = M.faceEdge q.1 q.2)
    (h : facePoint R (slotPoint R p s) = facePoint R (slotPoint R q t)) :
    cutSide R (interiorLabels M) p s = cutSide R (interiorLabels M) q t := by
  rw [facePoint_slotPoint, facePoint_slotPoint, ← he] at h
  obtain rfl := R.edgeInjOn _ hs ht h
  by_cases hb : M.faceEdge p.1 p.2 ∈ M.boundaryEdges
  · rw [same_boundary_slot he hb]
  · exact Quot.sound (r := sideIdentification R (interiorLabels M))
      ⟨p, q, s, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hb⟩, he, rfl, rfl⟩

/-- Only the vertex link argument remains after matching the open edges
and the open faces. The vertex hypothesis concerns the original corner
representatives and uses the actual side endpoint identifications. -/
theorem fully_sewn_eq_of_corner_fibres (R : CellRealization K M)
    (hcorner : ∀ (q r : Fin f) (i j : Fin 3), M.corner q i = M.corner r j →
      Quot.mk (sideIdentification R (interiorLabels M)) ⟨q, StdSimplex.single i⟩ =
        Quot.mk (sideIdentification R (interiorLabels M)) ⟨r, StdSimplex.single j⟩)
    {x y : FacePoints f} (hxy : facePoint R x = facePoint R y) :
    Quot.mk (sideIdentification R (interiorLabels M)) x =
      Quot.mk (sideIdentification R (interiorLabels M)) y := by
  obtain ⟨l, hx⟩ := exists_cellStratum R x
  obtain ⟨m, hy⟩ := exists_cellStratum R y
  have he := stratum_label_eq R hx hy hxy
  cases hx <;> cases hy <;> try solve
    | have hdim := congrArg (fun l : CellLabel K => l.1) he
      simp at hdim
  next q i r j =>
    exact hcorner q r i j (R.vertexCell.injective (eq_of_heq (Sigma.mk.inj_iff.mp he).2))
  next p s hs q t ht =>
    exact fully_sewn_side_eq R hs ht
      (R.edgeCell.injective (eq_of_heq (Sigma.mk.inj_iff.mp he).2)) hxy
  next q s hs r t ht =>
    have hqr := R.faceCell.injective (eq_of_heq (Sigma.mk.inj_iff.mp he).2)
    subst r
    obtain rfl := R.faceInjOn q hs ht hxy
    rfl

variable {X : Surface} {c : Fin 3 → SimpleGeodesic X} {A : CuffCollars c}
variable {C : CutCore A} {k : Fin C.count} {P : PieceCW C k}

/-- The sewn compact model maps to the realized piece. A proof of the
corner identifications is the remaining input for this comparison. -/
theorem exists_fully_sewn_homeomorph_of_corner_fibres (T : SideMeshData C k P)
    (hcorner : ∀ (q r : Fin T.f) (i j : Fin 3), T.mesh.corner q i = T.mesh.corner r j →
      Quot.mk (sideIdentification T.cells (interiorLabels T.mesh)) ⟨q, StdSimplex.single i⟩ =
        Quot.mk (sideIdentification T.cells (interiorLabels T.mesh)) ⟨r, StdSimplex.single j⟩) :
    ∃ E : TreeCut T.cells (interiorLabels T.mesh) ≃ₜ C.piece k,
      ∀ z, E z = cutPoint T.cells (interiorLabels T.mesh) z := by
  let F := cutPoint T.cells (interiorLabels T.mesh)
  have hi : Injective F := by
    intro x y h
    obtain ⟨p, rfl⟩ := Quot.exists_rep x
    obtain ⟨q, rfl⟩ := Quot.exists_rep y
    exact fully_sewn_eq_of_corner_fibres T.cells hcorner h
  have hs := (cutPoint_quotient T (interiorLabels T.mesh)).surjective
  exact ⟨(Equiv.ofBijective F ⟨hi, hs⟩).toHomeomorphOfContinuousClosed
    F.continuous F.continuous.isClosedMap, fun _ => rfl⟩

end Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsSewnFibres
