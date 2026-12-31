/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsForest
public import Bolza.PaperSkeleton.BersDraft.CutMeshSideAdapter

@[expose] public section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsAssembly

open Model Geodesics CutMeshBase CutMeshDualTree CutMeshEqualityPantsForest
open CutMeshSideAdapter CutMeshSideData
open CutTopologyCuffCylinder CutTopologyCutCore CutTopologyCoreEuler CutTopologyCWInputs

variable {X : Surface} {c : Fin 3 → SimpleGeodesic X} {A : CuffCollars c}
variable {C : CutCore A} {k : Fin C.count} {K : PieceCW C k}

/-- For the actual mesh with three cuffs, there is a dual tree whose
retained nonboundary labels form a forest. -/
theorem exists_pants_forest (T : SideMeshData C k K)
    (hχ : eulerCount K.complex = -1) (hb : C.boundaryCount k = 3) :
    ∃ removed : Finset (Fin T.e), DualTree T.mesh Finset.univ removed ∧
      (primal T.mesh.ends (forestEdges T.mesh removed)).IsAcyclic := by
  obtain ⟨removed, D⟩ := exists_dualTree T.mesh
  rw [sideEuler_eq T] at hχ
  have hcapped : (T.v : ℤ) - (T.e : ℤ) + (T.f : ℤ) + (C.boundaryCount k : ℤ) = 2 := by
    rw [hχ, hb] <;> rfl
  exact ⟨removed, D, forest_acyclic D hcapped⟩

end Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsAssembly
