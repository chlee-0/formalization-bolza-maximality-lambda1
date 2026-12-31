/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.TorusSideHandleAffineCompression
public import Bolza.TorusTwoHoledCutClosedLeaf

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.TorusSideHandleActualLeafTrace

open Set Topology PaperSkeleton.Model PaperSkeleton.Geodesics
open PaperSkeleton.BersDraft.CutMeshCellRealization
open PaperSkeleton.BersDraft.CutMeshExistNativeSimplex
open PaperSkeleton.BersDraft.CutMeshEqualityPantsNativeRefinement
open PaperSkeleton.BersDraft.CutTopologyTriangleProjection
open ThinPartNativeHalfspaces
open TorusTwoHoledCutIndexedCore TorusTwoHoledCutMarkedClipping
open TorusTwoHoledCutClippedTriangles TorusTwoHoledCutClippedRefinement
open TorusTwoHoledCutCompatibleCore TorusTwoHoledCutClosedPolygon TorusTwoHoledCutClosedLeaf
open TorusSideHandleAffineCompression TorusSideHandleAffineFaceLift
open scoped UpperHalfPlane

variable {X : Surface} {n : ℕ} {c : Fin n → SimpleGeodesic X} {A : Collars c}
variable {o : ℍ} {P : MarkedClipping c o} {d : ℕ}

private theorem patchParam_eq_leafChart (q : RefinedFace P d) (T : TrianglePatch X)
    (hx : T.x = q.2.val.x) (hy : T.p = q.2.val.y) (hz : T.q = q.2.val.z) (t : FaceDomain) :
    patchParam T t = (leafChart q t).val := by
  apply coordinates_injective
  change coordinates (affineFaceLift T.x T.p T.q t) = _
  rw [affineFaceLift_coordinates, hx, hy, hz]
  exact (nativeSimplexChart_coordinates _ _ _
    (NativeTriangle.descendant_det_ne (triangle_nondegenerate P q.1) q.2.property) t).symm

/-- The closed leaf constructor retains the pointwise affine trace
required by the edge developments. -/
theorem affineFaceCompression_simplexMap (C : CompatibleCore A) (q : RefinedFace P d)
    (G : ClosedPolygon C.compression P q.1.1) (k : Fin C.core.count)
    (hside : ∀ u : ℍ, coordinates u ∈ interior q.1.1.val → X.projection u ∈ C.core.side k)
    (T : TrianglePatch X) (hx : T.x = q.2.val.x) (hy : T.p = q.2.val.y) (hz : T.q = q.2.val.z) :
    AffineFaceCompression C.core k T (simplexMap C q G k hside) := by
  intro t ht
  have ht' : X.projection (patchParam T t) = X.projection (leafChart q t).val :=
    congrArg X.projection (patchParam_eq_leafChart q T hx hy hz t)
  obtain ⟨hu, he⟩ := simplexMap_open_formula C q G k hside t ht
  have hv : X.projection (patchParam T t) ∈ C.core.side k := by rwa [ht']
  refine ⟨hv, ?_⟩
  exact (congrArg (fun y : C.core.side k => (C.core.compress k y).val) (Subtype.ext ht')).trans he.symm

end Bolza.TorusSideHandleActualLeafTrace
