/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.TorusSideHandleAffineCompression
public import Bolza.TorusTwoHoledCutNativeFanCoverage
import Bolza.PaperSkeleton.BersDraft.CutMeshTriangleInterior
import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsTriangleCoordinates
import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsNativePatchTrace

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.TorusSideHandleAffinePatchTrace

open Set Topology MeasureTheory PaperSkeleton.Model PaperSkeleton.Geodesics
open PaperSkeleton.BersDraft.CutMeshCellRealization
open PaperSkeleton.BersDraft.CutTopologyTriangleProjection
open PaperSkeleton.BersDraft.CutMeshTriangleCoordinates
open PaperSkeleton.BersDraft.CutMeshTriangleInterior (mem_triangle_interior_iff_weights)
open PaperSkeleton.BersDraft.CutMeshEqualityPantsTriangleCoordinates
  (triangleChart triangleChart_val triangleChart_positive)
open PaperSkeleton.BersDraft.CutMeshEqualityPantsNativePatchTrace (projected_triangle_ae_interior)
open ThinPartFanTriangles (triangle)
open ThinPartNativeHalfspaces (coordinates coordinates_injective)
open TorusTwoHoledCutIndexedCore TorusTwoHoledCutNativeFanCoverage
open TorusSideHandleAffineCompression TorusSideHandleAffineFaceLift

variable {X : Surface} {n : ℕ} {c : Fin n → SimpleGeodesic X} {A : Collars c}
variable {D : Core A} {k : Fin D.count}

/-- Positive weights parametrize the entire interior of the native patch. -/
theorem patchParam_positive_image (P : TrianglePatch X) :
    patchParam P '' positiveWeights = interior (triangle P.x P.p P.q) := by
  ext z
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact (affineFaceLift_mem_interior P.nondegenerate t).mpr ht
  · intro hz
    let w := faceWeights P.x P.p P.q (coordinates z)
    have hw : 0 < w.1 ∧ 0 < w.2 ∧ w.1 + w.2 < 1 :=
      (mem_triangle_interior_iff_weights P.x P.p P.q P.nondegenerate z).mp hz
    let v : PaperSkeleton.BersDraft.CutMeshEqualityPantsTriangleCoordinates.triangle :=
      ⟨w, hw.1.le, hw.2.1.le, hw.2.2.le⟩
    let t := triangleChart.symm v
    have hvs : triangleChart t = v := triangleChart.apply_symm_apply v
    have htv : (triangleChart t).val = w := congrArg
      (fun a : PaperSkeleton.BersDraft.CutMeshEqualityPantsTriangleCoordinates.triangle => a.val) hvs
    have ht : t ∈ positiveWeights := by
      apply (triangleChart_positive t).mpr
      rw [htv]
      exact hw
    refine ⟨t, ht, ?_⟩
    apply coordinates_injective
    change coordinates (affineFaceLift P.x P.p P.q t) = coordinates z
    rw [affineFaceLift_coordinates, ← triangleChart_val, htv]
    exact faceAffine_weights P.x P.p P.q P.nondegenerate (coordinates z)

/-- The forward formula identifies the pulled open face as a set. -/
theorem pullToSide_eq_projected_interior (P : TrianglePatch X) (G : C(FaceDomain, D.piece k))
    (h : AffineFaceCompression D k P G) :
    pullToSide D k (G '' positiveWeights) = X.projection '' interior (triangle P.x P.p P.q) := by
  ext x
  constructor
  · rintro ⟨hx, y, ⟨t, ht, rfl⟩, he⟩
    obtain ⟨hy, ht'⟩ := h t ht
    have hxy : D.compress k ⟨X.projection (patchParam P t), hy⟩ = D.compress k ⟨x, hx⟩ :=
      Subtype.ext (ht'.trans he)
    refine ⟨patchParam P t, ?_, congrArg (fun a : D.side k => a.val) ((D.compress k).injective hxy)⟩
    exact (affineFaceLift_mem_interior P.nondegenerate t).mpr ht
  · rintro ⟨z, hz, rfl⟩
    rw [← patchParam_positive_image P] at hz
    obtain ⟨t, ht, rfl⟩ := hz
    obtain ⟨hy, he⟩ := h t ht
    exact ⟨hy, G t, ⟨t, ht, rfl⟩, he.symm⟩

/-- The same geometric agreement supplies the measure trace of the face. -/
theorem patchTrace_of_affine_compression (P : TrianglePatch X) (G : C(FaceDomain, D.piece k))
    (h : AffineFaceCompression D k P G) :
    P.face =ᵐ[PaperSkeleton.Model.volume X] pullToSide D k (G '' positiveWeights) := by
  rw [pullToSide_eq_projected_interior P G h]
  exact projected_triangle_ae_interior X P.x P.p P.q P.nondegenerate

end Bolza.TorusSideHandleAffinePatchTrace
