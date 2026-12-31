/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.TorusTwoHoledCutClosedLeaf
public import Bolza.TorusTwoHoledGeomNativeSimplexOrder
public import Bolza.ThinPartNativeHalfspaces
import Bolza.TorusTwoHoledGeomClippedLeafInteriors
import Bolza.TorusTwoHoledGeomAffineFaceStrata

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.TorusTwoHoledGeomClippedAffineFormula

open Set Topology PaperSkeleton.Model PaperSkeleton.Geodesics
open PaperSkeleton.BersDraft.CutMeshCellRealization
open PaperSkeleton.BersDraft.CutMeshEqualityPantsNativeRefinement
open PaperSkeleton.BersDraft.CutMeshExistNativeSimplex
open PaperSkeleton.BersDraft.CutMeshTriangleCoordinates (faceAffine)
open PaperSkeleton.BersDraft.CutTopologyTriangleProjection
open TorusTwoHoledCutIndexedCore TorusTwoHoledCutMarkedClipping TorusTwoHoledCutClippedRefinement
open TorusTwoHoledCutClippedTriangles (triangle_nondegenerate)
open TorusTwoHoledCutCompatibleCore TorusTwoHoledCutClosedPolygon TorusTwoHoledCutClosedLeaf
open TorusSideHandleAffineCompression TorusTwoHoledGeomNativeSimplexOrder
open TorusTwoHoledGeomClippedLeafInteriors TorusTwoHoledGeomAffineFaceStrata
open ThinPartNativeHalfspaces
open scoped UpperHalfPlane

variable {X : Surface} {n : ℕ} {c : Fin n → SimpleGeodesic X} {A : Collars c}
variable {o : ℍ} {M : MarkedClipping c o} {d : ℕ}

/-- The indexed closed leaf map has the ordered affine formula after
relabeling the patch by its three actual vertices. -/
theorem clipped_simplex_affine_compression (C : CompatibleCore A) (q : RefinedFace M d)
    (L : ClosedPolygon C.compression M q.1.1) (k : Fin C.core.count)
    (hs : ∀ u : ℍ, coordinates u ∈ interior q.1.1.val → X.projection u ∈ C.core.side k)
    (P : TrianglePatch X) (hx : P.x = q.2.val.x) (hy : P.p = q.2.val.y) (hz : P.q = q.2.val.z) :
    AffineFaceCompression C.core k P (simplexMap C q L k hs) := by
  apply affineFaceCompression_of_native_chart
  intro t ht
  have he :
      (leafChart q t).val = (nativeSimplexChart P.x P.p P.q P.nondegenerate t).val := by
    apply coordinates_injective
    calc
      coordinates (leafChart q t).val =
          faceAffine q.2.val.x q.2.val.y q.2.val.z (t.weights 1, t.weights 2) :=
        nativeSimplexChart_coordinates _ _ _
          (NativeTriangle.descendant_det_ne (triangle_nondegenerate M q.1) q.2.property) t
      _ = faceAffine P.x P.p P.q (t.weights 1, t.weights 2) := by rw [hx, hy, hz]
      _ = coordinates (nativeSimplexChart P.x P.p P.q P.nondegenerate t).val :=
        (nativeSimplexChart_coordinates P.x P.p P.q P.nondegenerate t).symm
  obtain ⟨ht', hf⟩ := simplexMap_open_formula C q L k hs t ht
  have ht'' : X.projection (nativeSimplexChart P.x P.p P.q P.nondegenerate t).val ∈ C.core.side k :=
    he ▸ ht'
  have ep :
      (⟨X.projection (leafChart q t).val, ht'⟩ : C.core.side k) =
        ⟨X.projection (nativeSimplexChart P.x P.p P.q P.nondegenerate t).val, ht''⟩ :=
    Subtype.ext (congrArg X.projection he)
  exact ⟨ht'', hf.trans (congrArg (fun x : C.core.side k => (C.core.compress k x).val) ep)⟩

/-- Reindexing the actual clipped leaves preserves disjointness of the
open face strata on any one compact piece. -/
theorem numbered_clipped_open_faces_disjoint {D : Core A} {k : Fin D.count} {f : ℕ}
    (label : Fin f → RefinedFace M d) (hl : Function.Injective label)
    (P : Fin f → TrianglePatch X) (G : Fin f → C(FaceDomain, D.piece k))
    (hx : ∀ j, (P j).x = (label j).2.val.x) (hy : ∀ j, (P j).p = (label j).2.val.y)
    (hz : ∀ j, (P j).q = (label j).2.val.z) (h : ∀ j, AffineFaceCompression D k (P j) (G j)) :
    Pairwise fun q r => Disjoint (G q '' positiveWeights) (G r '' positiveWeights) := by
  apply affine_face_images_disjoint G P h
  intro q r hqr
  rw [hx q, hy q, hz q, hx r, hy r, hz r]
  exact projected_clipped_leaf_interiors_disjoint M d (hl.ne hqr)

end Bolza.TorusTwoHoledGeomClippedAffineFormula
