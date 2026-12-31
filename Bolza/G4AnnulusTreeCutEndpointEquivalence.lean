/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.CutMeshPlanarNormalRimEndpoints

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.G4AnnulusTreeCutEndpointEquivalence

open Set Topology Convexity
open PaperSkeleton.BersDraft.CutMeshBase PaperSkeleton.BersDraft.CutMeshCellRealization
open PaperSkeleton.BersDraft.CutMeshEqualityPantsEdgeInterval
open CutMeshPlanarNormalBridgeRim CutMeshPlanarNormalEndpoint

variable {Y S : Type} [TopologicalSpace Y] {v e f b : ℕ}
variable {K : CWComplex (univ : Set Y)} {M : SurfaceMesh v e f b} {removed : Finset (Fin e)}

/-- The endpoint input to the marked disk comparison, for the full
family of retained forest and cuff arcs in their original parameters. -/
def TreeCutEndpointEquivalence (R : CellRealization K M)
    (a : RetainedSlot M removed → unitInterval → S) : Prop :=
  ∀ (p q : RetainedSlot M removed) (i j : Fin 2),
    endPoint R (p, i) = endPoint R (q, j) ↔
      a p (edgeInterval (StdSimplex.single i)) = a q (edgeInterval (StdSimplex.single j))

end Bolza.G4AnnulusTreeCutEndpointEquivalence
