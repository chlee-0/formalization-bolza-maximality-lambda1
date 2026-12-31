/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.TorusSideHandleNativeFaceRange
import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsTriangleCoordinates

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.TorusSideHandleNativeOpenLift

open Set Topology PaperSkeleton.Model PaperSkeleton.Geodesics
open PaperSkeleton.BersDraft.CutMeshCellRealization
open PaperSkeleton.BersDraft.CutMeshEqualityPantsTriangleCoordinates (positiveWeights_dense)
open PaperSkeleton.BersDraft.CutTopologyTriangleProjection
open ThinPartAmbientCharts (branch branch_symm)
open ThinPartEmbeddedCollar (ambientProjection)
open ThinPartFanTriangles (triangle)
open TorusTwoHoledCutIndexedCore TorusTwoHoledCutIndexedMesh
open TorusSideHandleFaceOpenness TorusSideHandleNativeFaceRange TorusTwoHoledCutNativeFanCoverage
open scoped UpperHalfPlane

variable {X : Surface} {n : ℕ} {c : Fin n → SimpleGeodesic X} {A : Collars c}
variable {D : Core A} {k : Fin D.count}

/-- The parameters whose realized values lie where the recorded
compression has an inverse. -/
def FaceInteriorDomain (T : RealizedPiece D k) (q : Fin T.f) : Set FaceDomain :=
  (fun t => (T.cells.faceMap q t).val) ⁻¹' interior (D.piece k)

theorem isOpen_faceInteriorDomain (T : RealizedPiece D k) (q : Fin T.f) :
    IsOpen (FaceInteriorDomain T q) :=
  isOpen_interior.preimage (continuous_subtypeVal.comp (T.cells.faceMap q).continuous)

/-- The pointwise original-side value of the realized face parameter. -/
def faceReadout (T : RealizedPiece D k) (q : Fin T.f) : C(FaceInteriorDomain T q, X.carrier) := by
  let I (t : FaceInteriorDomain T q) : interior (D.piece k) := ⟨(T.cells.faceMap q t.val).val, t.property⟩
  have hI : Continuous I := (continuous_subtypeVal.comp
    ((T.cells.faceMap q).continuous.comp continuous_subtypeVal)).subtype_mk (fun t => t.property)
  exact ⟨fun t => ((D.compress k).symm (I t)).val,
    continuous_subtypeVal.comp ((D.compress k).symm.continuous.comp hI)⟩

theorem faceReadout_apply (T : RealizedPiece D k) (q : Fin T.f) (t : FaceDomain)
    (ht : t ∈ FaceInteriorDomain T q) :
    faceReadout T q ⟨t, ht⟩ = ((D.compress k).symm ⟨(T.cells.faceMap q t).val, ht⟩).val :=
  rfl

private theorem readout_mem_pulled_face (T : RealizedPiece D k) (q : Fin T.f)
    (t : FaceInteriorDomain T q) (ht : t.val ∈ positiveWeights) :
    faceReadout T q t ∈ pullToSide D k (T.cells.faceMap q '' positiveWeights) := by
  let v : interior (D.piece k) := ⟨(T.cells.faceMap q t.val).val, t.property⟩
  let u := (D.compress k).symm v
  refine ⟨u.property, T.cells.faceMap q t.val, ⟨t.val, ht, rfl⟩, ?_⟩
  exact (congrArg (fun z : interior (D.piece k) => z.val)
    ((D.compress k).apply_symm_apply v)).symm

/-- The native patch contains the readout at every face parameter in
the interior of the core, including limits on open interior edges. -/
theorem faceReadout_mem_patch (T : RealizedPiece D k) (q : Fin T.f) (t : FaceInteriorDomain T q) :
    faceReadout T q t ∈ (T.patch q).face := by
  let V := (Subtype.val : FaceInteriorDomain T q → FaceDomain) ⁻¹' (positiveWeights : Set FaceDomain)
  have hE : IsOpenEmbedding (Subtype.val : FaceInteriorDomain T q → FaceDomain) :=
    (isOpen_faceInteriorDomain T q).isOpenEmbedding_subtypeVal
  have ht : t ∈ closure V := by
    change t ∈ closure ((Subtype.val : FaceInteriorDomain T q → FaceDomain) ⁻¹' positiveWeights)
    rw [← hE.isOpenMap.preimage_closure_eq_closure_preimage hE.continuous]
    exact positiveWeights_dense t.val
  have hsubset : V ⊆ (faceReadout T q) ⁻¹' (T.patch q).face :=
    fun u hu => pulled_face_subset_patch T q (readout_mem_pulled_face T q u hu)
  exact closure_minimal hsubset ((patch_face_closed (T.patch q)).preimage (faceReadout T q).continuous) ht

private theorem inverse_branch_value (P : TrianglePatch X) {z : ℍ} {y : X.carrier}
    (he : X.projection z = y) :
    (branch X.group X.disjoint P.center).symm z = X.quotient.symm y := by
  apply X.quotient.injective
  rw [branch_symm, X.projection_eq, X.quotient.apply_symm_apply, he]

private theorem readout_mem_branch_source (T : RealizedPiece D k) (q : Fin T.f)
    (t : FaceInteriorDomain T q) :
    X.quotient.symm (faceReadout T q t) ∈ (branch X.group X.disjoint (T.patch q).center).source := by
  obtain ⟨z, hz, he⟩ := faceReadout_mem_patch T q t
  rw [← inverse_branch_value (T.patch q) he]
  exact (branch X.group X.disjoint (T.patch q).center).map_target ((T.patch q).inBranch hz)

/-- The selected native branch lifts the actual uncompressed face
pointwise wherever the inverse compression is defined. -/
@[no_expose] def nativeOpenFaceLift (T : RealizedPiece D k) (q : Fin T.f) : C(FaceInteriorDomain T q, ℍ) := by
  let E := branch X.group X.disjoint (T.patch q).center
  let G (t : FaceInteriorDomain T q) : E.source :=
    ⟨X.quotient.symm (faceReadout T q t), readout_mem_branch_source T q t⟩
  have hG : Continuous G := (X.quotient.symm.continuous.comp (faceReadout T q).continuous).subtype_mk _
  exact ⟨fun t => (E.toHomeomorphSourceTarget (G t)).val,
    continuous_subtypeVal.comp (E.toHomeomorphSourceTarget.continuous.comp hG)⟩

theorem nativeOpenFaceLift_eq_of_projects (T : RealizedPiece D k) (q : Fin T.f)
    (t : FaceInteriorDomain T q) {z : ℍ} (hz : z ∈ triangle (T.patch q).x (T.patch q).p (T.patch q).q)
    (he : X.projection z = faceReadout T q t) : nativeOpenFaceLift T q t = z := by
  change branch X.group X.disjoint (T.patch q).center (X.quotient.symm (faceReadout T q t)) = z
  rw [← inverse_branch_value (T.patch q) he]
  exact (branch X.group X.disjoint (T.patch q).center).right_inv ((T.patch q).inBranch hz)

theorem nativeOpenFaceLift_mem_triangle (T : RealizedPiece D k) (q : Fin T.f) (t : FaceInteriorDomain T q) :
    nativeOpenFaceLift T q t ∈ triangle (T.patch q).x (T.patch q).p (T.patch q).q := by
  obtain ⟨z, hz, he⟩ := faceReadout_mem_patch T q t
  rw [nativeOpenFaceLift_eq_of_projects T q t hz he]
  exact hz

theorem projection_nativeOpenFaceLift (T : RealizedPiece D k) (q : Fin T.f) (t : FaceInteriorDomain T q) :
    X.projection (nativeOpenFaceLift T q t) = faceReadout T q t := by
  obtain ⟨z, hz, he⟩ := faceReadout_mem_patch T q t
  rw [nativeOpenFaceLift_eq_of_projects T q t hz he]
  exact he

/-- Every indexed face has a pointwise continuous native lift on its
whole open reference simplex. -/
def openSimplexLift (T : RealizedPiece D k) (q : Fin T.f) : C((positiveWeights : Set FaceDomain), ℍ) :=
  (nativeOpenFaceLift T q).comp
    ⟨fun t => ⟨t.val, positive_face_mem_interior T q t.property⟩, continuous_subtypeVal.subtype_mk _⟩

theorem projection_openSimplexLift (T : RealizedPiece D k) (q : Fin T.f)
    (t : (positiveWeights : Set FaceDomain)) :
    X.projection (openSimplexLift T q t) =
      ((D.compress k).symm ⟨(T.cells.faceMap q t.val).val, positive_face_mem_interior T q t.property⟩).val :=
  projection_nativeOpenFaceLift T q ⟨t.val, positive_face_mem_interior T q t.property⟩

end Bolza.TorusSideHandleNativeOpenLift
