/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsTreeDisk

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsTreeMarks

open Set Topology Function CutMeshBase CutMeshCellRealization CutMeshDualTree
open CutMeshEqualityPantsDisk CutMeshEqualityPantsPartialCut CutMeshEqualityPantsTreeDisk
open CutMeshEqualityPantsUnsewnSlots CutMeshEqualityPantsEdgeInterval

variable {Y : Type} [TopologicalSpace Y] {v e f b : ℕ}
variable {K : CWComplex (univ : Set Y)} {M : SurfaceMesh v e f b}
variable {removed : Finset (Fin e)}

theorem cutSide_closedEmbedding (R : CellRealization K M) (D : DualTree M Finset.univ removed)
    (p : Fin f × Fin 3) : IsClosedEmbedding (cutSide R removed p) := by
  obtain ⟨d⟩ := exists_markedCut R D
  let F := allFacesHomeomorph R removed
  letI cutT2 : T2Space (TreeCut R removed) := (d.chart.symm.trans F).t2Space
  apply (cutSide_continuous R removed p).isClosedEmbedding
  intro s t h
  have he : partialSide R removed ⟨p.1, Finset.mem_univ _⟩ p.2 s =
      partialSide R removed ⟨p.1, Finset.mem_univ _⟩ p.2 t :=
    F.injective ((allFacesHomeomorph_side R removed p s).trans
      (h.trans (allFacesHomeomorph_side R removed p t).symm))
  exact sideParameter_injective R p.1 p.2 (d.triangle_injective _ he)

theorem cutSide_open_disjoint (R : CellRealization K M) {p q : Fin f × Fin 3}
    (hp : M.faceEdge p.1 p.2 ∉ removed) {s : unitInterval} (h₀ : s ≠ 0) (h₁ : s ≠ 1)
    (t : EdgeDomain) (he : cutSide R removed p (edgeInterval.symm s) = cutSide R removed q t) :
    p = q := by
  have h := (allFacesHomeomorph R removed).injective
    ((allFacesHomeomorph_side R removed p (edgeInterval.symm s)).trans
      (he.trans (allFacesHomeomorph_side R removed q t).symm))
  exact unsewn_open_slot_disjoint R ⟨p.1, Finset.mem_univ _⟩ ⟨q.1, Finset.mem_univ _⟩
    p.2 q.2 (edgeInterval.symm s) t hp (reparameterized_interior R p.1 p.2 h₀ h₁) h

end Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsTreeMarks
