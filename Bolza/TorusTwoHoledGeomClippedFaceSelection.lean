/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.TorusTwoHoledGeomClippedAffineFormula
public import Bolza.TorusTwoHoledCutClippedSidePatches
import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsNativePatchTrace

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.TorusTwoHoledGeomClippedFaceSelection

open Set Topology MeasureTheory PaperSkeleton.Model PaperSkeleton.Geodesics
open PaperSkeleton.BersDraft.CutMeshCellRealization
open PaperSkeleton.BersDraft.CutMeshEqualityPantsNativeRefinement
open PaperSkeleton.BersDraft.CutMeshEqualityPantsNativePatchTrace
open PaperSkeleton.BersDraft.CutTopologyTriangleProjection
open PaperSkeleton.BersDraft.CutTopologyCellRegions
open TorusTwoHoledCutIndexedCore TorusTwoHoledCutMarkedClipping TorusTwoHoledCutClippedRefinement
open TorusTwoHoledCutClippedTriangles TorusTwoHoledCutClippedSidePatches
open TorusTwoHoledCutCompatibleCore TorusTwoHoledCutClosedPolygon TorusTwoHoledCutClosedLeaf
open TorusSideHandleAffineCompression TorusTwoHoledGeomClippedAffineFormula
open ThinPartNativeHalfspaces (coordinates)
open scoped UpperHalfPlane

variable {X : Surface} {n : ℕ} {c : Fin n → SimpleGeodesic X} {A : Collars c} {o : ℍ}

/-- Choose the actual closed polygon extensions and retain the ordered
vertices of every leaf when choosing its native branch. -/
structure ClippedFaceSelection (C : CompatibleCore A) (M : MarkedClipping c o) (d : ℕ) where
  label : regions M.axes o → Fin C.core.count
  side : ∀ R (u : ℍ), coordinates u ∈ interior R.val → X.projection u ∈ C.core.side (label R)
  polygon : ∀ R, ClosedPolygon C.compression M R
  patch : RefinedFace M d → TrianglePatch X
  ordered : ∀ q, (patch q).x = q.2.val.x ∧ (patch q).p = q.2.val.y ∧ (patch q).q = q.2.val.z

theorem exists_clipped_face_selection (C : CompatibleCore A) (M : MarkedClipping c o) :
    ∃ d, Nonempty (ClippedFaceSelection C M d) := by
  choose label hside using exists_polygon_side C.core M
  obtain ⟨d, patch, ho⟩ := exists_clipped_patches M
  exact ⟨d, ⟨⟨label, hside, fun R => Classical.choice (exists_closed_polygon C.compression M R),
    patch, ho⟩⟩⟩

variable {C : CompatibleCore A} {M : MarkedClipping c o} {d : ℕ}

abbrev SideLeaf (S : ClippedFaceSelection C M d) (k : Fin C.core.count) :=
  {q : RefinedFace M d // S.label q.1.1 = k}

def sideLeafMap (S : ClippedFaceSelection C M d) (k : Fin C.core.count) (q : SideLeaf S k) :
    C(FaceDomain, C.core.piece k) :=
  simplexMap C q.val (S.polygon q.val.1.1) k
    (fun u hu => q.property ▸ S.side q.val.1.1 u hu)

theorem side_leaf_affine_compression (S : ClippedFaceSelection C M d) (k : Fin C.core.count)
    (q : SideLeaf S k) :
    AffineFaceCompression C.core k (S.patch q.val) (sideLeafMap S k q) :=
  clipped_simplex_affine_compression C q.val (S.polygon q.val.1.1) k
    (fun u hu => q.property ▸ S.side q.val.1.1 u hu) (S.patch q.val)
    (S.ordered q.val).1 (S.ordered q.val).2.1 (S.ordered q.val).2.2

/-- The numbered leaves assigned to a side cover that side almost
everywhere. This uses the total native cover and the pointwise formula
to recover the side label of a point off the triangle boundaries. -/
theorem side_leaf_patches_cover (S : ClippedFaceSelection C M d) (k : Fin C.core.count) {f : ℕ}
    (E : Fin f ≃ SideLeaf S k) :
    ∀ᵐ x ∂(PaperSkeleton.Model.volume X), x ∈ C.core.side k → x ∈ ⋃ j, (S.patch (E j).val).face := by
  letI finiteLeaves : Finite (RefinedFace M d) := refinedFace_finite M d
  have ha (q : RefinedFace M d) :
      (S.patch q).face =ᵐ[PaperSkeleton.Model.volume X] X.projection '' interior q.2.val.region := by
    rw [TrianglePatch.face, (S.ordered q).1, (S.ordered q).2.1, (S.ordered q).2.2]
    exact projected_triangle_ae_interior X _ _ _
      (NativeTriangle.descendant_det_ne (triangle_nondegenerate M q.1) q.2.property)
  have hae := ae_all_iff.mpr ha
  filter_upwards [hae] with x hx hside
  have hcov : x ∈ ⋃ q, (S.patch q).face := by
    rw [clipped_patches_cover M d S.patch S.ordered]
    exact mem_univ x
  obtain ⟨q, hq⟩ := mem_iUnion.mp hcov
  obtain ⟨u, hu, hproj⟩ := (hx q).mp hq
  obtain ⟨t, ht⟩ := (leafChart q).surjective ⟨u, interior_subset hu⟩
  have htu : (leafChart q t).val = u := congrArg Subtype.val ht
  have ht' := (leafChart_interior q t).mp (show (leafChart q t).val ∈ interior q.2.val.region from htu.symm ▸ hu)
  obtain ⟨hm, _⟩ := simplexMap_open_formula C q (S.polygon q.1.1) (S.label q.1.1)
    (S.side q.1.1) t ht'
  rw [htu, hproj] at hm
  have he : S.label q.1.1 = k := by
    by_contra hn
    exact disjoint_left.mp (C.core.sideDisjoint hn) hm hside
  obtain ⟨j, hj⟩ := E.surjective ⟨q, he⟩
  have hqj : (E j).val = q := congrArg Subtype.val hj
  exact mem_iUnion.mpr ⟨j, hqj.symm ▸ hq⟩

end Bolza.TorusTwoHoledGeomClippedFaceSelection
