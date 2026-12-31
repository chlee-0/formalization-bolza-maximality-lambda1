/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.TorusTwoHoledCutIndexedMesh
public import Bolza.TorusSideHandleLiftedAttaching

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.TorusSideHandleFaceLiftData

open Set Topology Convexity PaperSkeleton.Model PaperSkeleton.Geodesics
open PaperSkeleton.BersDraft.CutMeshCellRealization
open ThinPartFanTriangles ThinPartTriangleSquare
open TorusTwoHoledCutIndexedCore TorusTwoHoledCutIndexedMesh
open TorusSideHandleLiftedAttaching TorusSideHandleSlotDevelopment
open scoped UpperHalfPlane

variable {X : Surface} {n : ℕ} {c : Fin n → SimpleGeodesic X} {A : Collars c}
variable {D : Core A} {k : Fin D.count}

/-- Ordered lifts of the native faces. The attaching condition is the
literal equality of the two projected edge maps in the recorded slot
parameters. It applies to the two occurrences of a self-incident edge too. -/
structure NativeFaceLifts (T : RealizedPiece D k) where
  lift : Fin T.f → C(FaceDomain, ℍ)
  nondegenerate : ∀ q,
    determinant (lift q (StdSimplex.single 0)) (lift q (StdSimplex.single 1)) (lift q (StdSimplex.single 2)) ≠ 0
  triangleTrace : ∀ q,
    triangle (lift q (StdSimplex.single 0)) (lift q (StdSimplex.single 1)) (lift q (StdSimplex.single 2)) =
      triangle (T.patch q).x (T.patch q).p (T.patch q).q
  attachTrace : ∀ (p q : Fin T.f × Fin 3), T.mesh.faceEdge p.1 p.2 ∉ T.mesh.boundaryEdges →
    T.mesh.faceEdge p.1 p.2 = T.mesh.faceEdge q.1 q.2 →
    ∀ s : EdgeDomain, X.projection (lift p.1 (StdSimplex.map (sideCorner p.2) s)) =
      X.projection (lift q.1 (StdSimplex.map (sideCorner q.2)
        ((T.cells.edgeParameter q.1 q.2).symm (T.cells.edgeParameter p.1 p.2 s))))

variable {T : RealizedPiece D k}

def NativeFaceLifts.vertices (F : NativeFaceLifts T) (q : Fin T.f) (i : Fin 3) : ℍ :=
  F.lift q (StdSimplex.single i)

private def sideLift (F : NativeFaceLifts T) (p : Fin T.f × Fin 3) : C(EdgeDomain, ℍ) :=
  (F.lift p.1).comp ⟨StdSimplex.map (sideCorner p.2), StdSimplex.continuous_map (R := ℝ) (sideCorner p.2)⟩

private theorem sideLift_vertex (F : NativeFaceLifts T) (p : Fin T.f × Fin 3) (i : Fin 2) :
    sideLift F p (StdSimplex.single i) = F.vertices p.1 (sideCorner p.2 i) := by
  change F.lift p.1 (StdSimplex.map (sideCorner p.2) (StdSimplex.single i)) = _
  simp only [StdSimplex.map_single, NativeFaceLifts.vertices]

/-- The two lifted sides can be developed onto one oriented edge. Its
parameter is obtained from the first slot via its recorded attaching map. -/
theorem NativeFaceLifts.exists_common_edge (F : NativeFaceLifts T) (p q : Fin T.f × Fin 3)
    (hp : T.mesh.faceEdge p.1 p.2 ∉ T.mesh.boundaryEdges)
    (hlabel : T.mesh.faceEdge p.1 p.2 = T.mesh.faceEdge q.1 q.2) :
    ∃ x y : ℍ, Nonempty (SlotDevelopment X (T.cells.edgeParameter p.1 p.2) (F.vertices p.1) p.2 x y) ∧
      Nonempty (SlotDevelopment X (T.cells.edgeParameter q.1 q.2) (F.vertices q.1) q.2 x y) := by
  let E := T.cells.edgeParameter p.1 p.2
  let B : C(EdgeDomain, ℍ) := (sideLift F p).comp ⟨E.symm, E.symm.continuous⟩
  refine ⟨B (StdSimplex.single 0), B (StdSimplex.single 1), ?_, ?_⟩
  · apply exists_slot_development_of_edge_lifts X E (F.vertices p.1) p.2 (sideLift F p) B (sideLift_vertex F p)
    intro s
    change X.projection (sideLift F p s) = X.projection (sideLift F p (E.symm (E s)))
    rw [E.symm_apply_apply]
  · apply exists_slot_development_of_edge_lifts X (T.cells.edgeParameter q.1 q.2) (F.vertices q.1) q.2
      (sideLift F q) B (sideLift_vertex F q)
    intro s
    exact F.attachTrace q p (hlabel ▸ hp) hlabel.symm s

end Bolza.TorusSideHandleFaceLiftData
