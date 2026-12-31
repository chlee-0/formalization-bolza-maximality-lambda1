/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.TorusSideHandleFaceLiftData
public import Bolza.TorusSideHandleInteriorEdges
import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsTriangleCoordinates
import Bolza.PaperSkeleton.BersDraft.CutMeshExistSlotReparametrization

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.TorusSideHandleOpenFaceTrace

open Set Topology Convexity PaperSkeleton.Model PaperSkeleton.Geodesics
open PaperSkeleton.ClosedGeodesicsLoops (projection_continuous)
open PaperSkeleton.BersDraft.CutMeshCellRealization
open PaperSkeleton.BersDraft.CutMeshEqualityPantsTriangleCoordinates (positiveWeights_dense)
open PaperSkeleton.BersDraft.CutMeshExistSlotReparametrization (edgePositive_dense)
open ThinPartFanTriangles ThinPartTriangleSquare
open TorusTwoHoledCutIndexedCore TorusTwoHoledCutIndexedMesh
open TorusSideHandleFaceLiftData TorusSideHandleInteriorEdges
open scoped UpperHalfPlane

variable {X : Surface} {n : ℕ} {c : Fin n → SimpleGeodesic X} {A : Collars c}
variable {D : Core A} {k : Fin D.count} {T : RealizedPiece D k}

/-- Pointwise parametrization of a native face on its open simplex,
where the compression can be inverted. No condition on the bank
endpoints of the compact piece is required. -/
def OpenFaceTrace (T : RealizedPiece D k) (L : Fin T.f → C(FaceDomain, ℍ)) : Prop :=
  ∀ (q : Fin T.f) (t : FaceDomain), t ∈ positiveWeights →
    ∀ hi : (T.cells.faceMap q t).val ∈ interior (D.piece k),
      X.projection (L q t) = ((D.compress k).symm ⟨(T.cells.faceMap q t).val, hi⟩).val

private theorem trace_of_mem_interior (L : Fin T.f → C(FaceDomain, ℍ))
    (hopen : OpenFaceTrace T L) (q : Fin T.f) (t : FaceDomain)
    (ht : (T.cells.faceMap q t).val ∈ interior (D.piece k)) :
    X.projection (L q t) = ((D.compress k).symm ⟨(T.cells.faceMap q t).val, ht⟩).val := by
  let S : Set FaceDomain := (fun s => (T.cells.faceMap q s).val) ⁻¹' interior (D.piece k)
  have hS : IsOpen S := isOpen_interior.preimage (continuous_subtypeVal.comp (T.cells.faceMap q).continuous)
  have hEmb : IsOpenEmbedding (Subtype.val : S → FaceDomain) := hS.isOpenEmbedding_subtypeVal
  have hDense : Dense ((Subtype.val : S → FaceDomain) ⁻¹' positiveWeights) := by
    intro u
    rw [← hEmb.isOpenMap.preimage_closure_eq_closure_preimage hEmb.continuous]
    exact positiveWeights_dense u.val
  let J (u : S) : interior (D.piece k) := ⟨(T.cells.faceMap q u.val).val, u.property⟩
  have hJ : Continuous J :=
    (continuous_subtypeVal.comp ((T.cells.faceMap q).continuous.comp continuous_subtypeVal)).subtype_mk _
  let G (u : S) : X.carrier := ((D.compress k).symm (J u)).val
  have hG : Continuous G := continuous_subtypeVal.comp ((D.compress k).symm.continuous.comp hJ)
  have hF : Continuous (fun u : S => X.projection (L q u.val)) :=
    (projection_continuous X).comp ((L q).continuous.comp continuous_subtypeVal)
  have he := Continuous.ext_on hDense hF hG fun u hu => hopen q u.val hu u.property
  exact congrFun he ⟨t, ht⟩

private theorem side_value (L : Fin T.f → C(FaceDomain, ℍ)) (hopen : OpenFaceTrace T L)
    (p : Fin T.f × Fin 3) (hp : T.mesh.faceEdge p.1 p.2 ∉ T.mesh.boundaryEdges)
    (s : EdgeDomain) (hs : s ∈ positiveWeights) :
    X.projection (L p.1 (StdSimplex.map (sideCorner p.2) ((T.cells.edgeParameter p.1 p.2).symm s))) =
      ((D.compress k).symm ⟨(T.cells.edgeMap (T.mesh.faceEdge p.1 p.2) s).val,
        open_edge_mem_interior T hp hs⟩).val := by
  let t := StdSimplex.map (sideCorner p.2) ((T.cells.edgeParameter p.1 p.2).symm s)
  have he : T.cells.faceMap p.1 t = T.cells.edgeMap (T.mesh.faceEdge p.1 p.2) s := by
    simp only [t, T.cells.faceSide, Homeomorph.apply_symm_apply]
  have ht : (T.cells.faceMap p.1 t).val ∈ interior (D.piece k) := he.symm ▸ open_edge_mem_interior T hp hs
  have heVal := congrArg (fun u : D.piece k => u.val) he
  refine (trace_of_mem_interior L hopen p.1 t ht).trans ?_
  exact congrArg (fun u : interior (D.piece k) => ((D.compress k).symm u).val) (Subtype.ext heVal)

private theorem projected_sides_eq (L : Fin T.f → C(FaceDomain, ℍ)) (hopen : OpenFaceTrace T L)
    (p q : Fin T.f × Fin 3) (hp : T.mesh.faceEdge p.1 p.2 ∉ T.mesh.boundaryEdges)
    (ha : T.mesh.faceEdge p.1 p.2 = T.mesh.faceEdge q.1 q.2) :
    (fun s : EdgeDomain => X.projection (L p.1 (StdSimplex.map (sideCorner p.2)
      ((T.cells.edgeParameter p.1 p.2).symm s)))) =
    fun s : EdgeDomain => X.projection (L q.1 (StdSimplex.map (sideCorner q.2)
      ((T.cells.edgeParameter q.1 q.2).symm s))) := by
  have hcont (r : Fin T.f × Fin 3) : Continuous (fun s : EdgeDomain => X.projection
      (L r.1 (StdSimplex.map (sideCorner r.2) ((T.cells.edgeParameter r.1 r.2).symm s)))) :=
    (projection_continuous X).comp ((L r.1).continuous.comp
      ((StdSimplex.continuous_map (R := ℝ) (sideCorner r.2)).comp (T.cells.edgeParameter r.1 r.2).symm.continuous))
  apply Continuous.ext_on edgePositive_dense (hcont p) (hcont q)
  intro s hs
  have he := congrArg (fun a : Fin T.e => (T.cells.edgeMap a s).val) ha
  exact (side_value L hopen p hp s hs).trans
    ((congrArg (fun u : interior (D.piece k) => ((D.compress k).symm u).val) (Subtype.ext he)).trans
      (side_value L hopen q (ha ▸ hp) s hs).symm)

/-- Agreement on the open faces suffices for the actual attaching maps.
First continue to open interior edges using the inverse compression;
then continue along each edge to its endpoints. -/
def nativeFaceLifts_of_openTrace (T : RealizedPiece D k) (L : Fin T.f → C(FaceDomain, ℍ))
    (hopen : OpenFaceTrace T L)
    (hdet : ∀ q,
      determinant (L q (StdSimplex.single 0)) (L q (StdSimplex.single 1)) (L q (StdSimplex.single 2)) ≠ 0)
    (htriangle : ∀ q,
      triangle (L q (StdSimplex.single 0)) (L q (StdSimplex.single 1)) (L q (StdSimplex.single 2)) =
        triangle (T.patch q).x (T.patch q).p (T.patch q).q) : NativeFaceLifts T where
  lift := L
  nondegenerate := hdet
  triangleTrace := htriangle
  attachTrace p q hp ha s := by
    have he := congrFun (projected_sides_eq L hopen p q hp ha) (T.cells.edgeParameter p.1 p.2 s)
    simpa only [Homeomorph.symm_apply_apply] using he

end Bolza.TorusSideHandleOpenFaceTrace
