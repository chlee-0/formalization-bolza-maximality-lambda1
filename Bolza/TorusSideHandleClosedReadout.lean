/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.TorusSideHandleNativeLiftExtension
import all Bolza.TorusSideHandleNativeOpenLift
import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsTriangleCoordinates

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.TorusSideHandleClosedReadout

open Set Topology PaperSkeleton.Model PaperSkeleton.Geodesics
open PaperSkeleton.BersDraft.CutMeshCellRealization
open PaperSkeleton.BersDraft.CutMeshEqualityPantsTriangleCoordinates (positiveWeights_dense)
open ThinPartAmbientCharts (branch)
open ThinPartFanTriangles (triangle)
open TorusTwoHoledCutIndexedCore TorusTwoHoledCutIndexedMesh
open TorusSideHandleFaceOpenness TorusSideHandleNativeFaceRange TorusSideHandleNativeOpenLift
open TorusSideHandleOpenFaceTrace
open scoped UpperHalfPlane

variable {X : Surface} {n : ℕ} {c : Fin n → SimpleGeodesic X} {A : Collars c}
variable {D : Core A} {k : Fin D.count}

/-- A continuous map on the compact piece agrees with its inverse
compression wherever that inverse is defined. -/
def ExtendsInverseCompression (D : Core A) (k : Fin D.count)
    (F : C((D.piece k), X.carrier)) : Prop :=
  ∀ z : interior (D.piece k), F ⟨z.val, interior_subset z.property⟩ = ((D.compress k).symm z).val

private theorem value_at_interior (T : RealizedPiece D k) (F : C((D.piece k), X.carrier))
    (hF : ExtendsInverseCompression D k F) (q : Fin T.f) (t : FaceDomain)
    (ht : (T.cells.faceMap q t).val ∈ interior (D.piece k)) :
    F (T.cells.faceMap q t) = ((D.compress k).symm ⟨(T.cells.faceMap q t).val, ht⟩).val :=
  hF ⟨(T.cells.faceMap q t).val, ht⟩

private theorem value_mem_patch (T : RealizedPiece D k) (F : C((D.piece k), X.carrier))
    (hF : ExtendsInverseCompression D k F) (q : Fin T.f) (t : FaceDomain) :
    F (T.cells.faceMap q t) ∈ (T.patch q).face := by
  have hclosed : IsClosed ((F ∘ T.cells.faceMap q) ⁻¹' (T.patch q).face) :=
    (patch_face_closed (T.patch q)).preimage (F.continuous.comp (T.cells.faceMap q).continuous)
  have hsub : (positiveWeights : Set FaceDomain) ⊆ (F ∘ T.cells.faceMap q) ⁻¹' (T.patch q).face := by
    intro s hs
    have h := positive_face_mem_interior T q hs
    change F (T.cells.faceMap q s) ∈ (T.patch q).face
    rw [value_at_interior T F hF q s h, ← faceReadout_apply T q s h]
    exact faceReadout_mem_patch T q ⟨s, h⟩
  exact closure_minimal hsub hclosed (positiveWeights_dense t)

private theorem value_mem_branch_source (T : RealizedPiece D k) (F : C((D.piece k), X.carrier))
    (hF : ExtendsInverseCompression D k F) (q : Fin T.f) (t : FaceDomain) :
    X.quotient.symm (F (T.cells.faceMap q t)) ∈ (branch X.group X.disjoint (T.patch q).center).source := by
  obtain ⟨z, hz, he⟩ := value_mem_patch T F hF q t
  rw [← inverse_branch_value (T.patch q) he]
  exact (branch X.group X.disjoint (T.patch q).center).map_target ((T.patch q).inBranch hz)

/-- The chosen native branch lifts the entire closed simplex once the
inverse compression is continuous on the compact piece. -/
@[no_expose] def closedFaceLift (T : RealizedPiece D k) (F : C((D.piece k), X.carrier))
    (hF : ExtendsInverseCompression D k F) (q : Fin T.f) : C(FaceDomain, ℍ) := by
  let E := branch X.group X.disjoint (T.patch q).center
  let G (t : FaceDomain) : E.source :=
    ⟨X.quotient.symm (F (T.cells.faceMap q t)), value_mem_branch_source T F hF q t⟩
  have hG : Continuous G :=
    (X.quotient.symm.continuous.comp (F.continuous.comp (T.cells.faceMap q).continuous)).subtype_mk
      (value_mem_branch_source T F hF q)
  exact ⟨fun t => (E.toHomeomorphSourceTarget (G t)).val,
    continuous_subtypeVal.comp (E.toHomeomorphSourceTarget.continuous.comp hG)⟩

/-- The native branch identifies any point of the patch with the same
projected readout. -/
theorem closedFaceLift_eq_of_projects (T : RealizedPiece D k) (F : C((D.piece k), X.carrier))
    (hF : ExtendsInverseCompression D k F) (q : Fin T.f) (t : FaceDomain) {z : ℍ}
    (hz : z ∈ triangle (T.patch q).x (T.patch q).p (T.patch q).q)
    (he : X.projection z = F (T.cells.faceMap q t)) : closedFaceLift T F hF q t = z := by
  change branch X.group X.disjoint (T.patch q).center (X.quotient.symm (F (T.cells.faceMap q t))) = z
  rw [← inverse_branch_value (T.patch q) he]
  exact (branch X.group X.disjoint (T.patch q).center).right_inv ((T.patch q).inBranch hz)

theorem projection_closedFaceLift (T : RealizedPiece D k) (F : C((D.piece k), X.carrier))
    (hF : ExtendsInverseCompression D k F) (q : Fin T.f) (t : FaceDomain) :
    X.projection (closedFaceLift T F hF q t) = F (T.cells.faceMap q t) := by
  obtain ⟨z, hz, he⟩ := value_mem_patch T F hF q t
  rw [closedFaceLift_eq_of_projects T F hF q t hz he]
  exact he

theorem closedFaceLift_mem_triangle (T : RealizedPiece D k) (F : C((D.piece k), X.carrier))
    (hF : ExtendsInverseCompression D k F) (q : Fin T.f) (t : FaceDomain) :
    closedFaceLift T F hF q t ∈ triangle (T.patch q).x (T.patch q).p (T.patch q).q := by
  obtain ⟨z, hz, he⟩ := value_mem_patch T F hF q t
  rw [closedFaceLift_eq_of_projects T F hF q t hz he]
  exact hz

/-- The closed lifts satisfy the pointwise condition on the original
indexed mesh, for any number of cuffs. -/
theorem openFaceTrace_closedFaceLift (T : RealizedPiece D k) (F : C((D.piece k), X.carrier))
    (hF : ExtendsInverseCompression D k F) : OpenFaceTrace T (closedFaceLift T F hF) := by
  intro q t _ ht
  exact (projection_closedFaceLift T F hF q t).trans (value_at_interior T F hF q t ht)

end Bolza.TorusSideHandleClosedReadout
