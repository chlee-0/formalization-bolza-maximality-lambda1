/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutTopologyClosedPolygonFamily
import Bolza.PaperSkeleton.BersDraft.CutMeshCoreDensity
import Bolza.PaperSkeleton.BersDraft.CutTopologyNativeFanCover
import Bolza.ThinPartQuotientNullity

@[expose] public section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshPolygonCover

open Set Topology Model Geodesics
open CutMeshCoreDensity CutTopologyCuffAxes CutTopologyCuffCylinder CutTopologyCutCore
open CutTopologyCellRegions CutTopologyPolygonBoundary CutTopologyPolygonClosedMap
open CutTopologyPolygonInteriorDomain CutTopologyNativeFanCover CutTopologyTruncation
open ThinPartNativeHalfspaces ThinPartCellRadial ThinPartNativeDirichlet
open scoped UpperHalfPlane

variable {X : Surface} {c : Fin 3 → SimpleGeodesic X} {A : CuffAxes c}
variable {D : CuffCollars c} {x : ℍ} {C : CutCore D}

theorem exists_polygonLift_eq (z : regions A x → centers A x)
    (hz : ∀ R, weakRegion A x (z R).val = R.val) {u : ℍ} (hu : u ∈ cell X.group x) :
    ∃ R : regions A x, ∃ p : weakRegion A x (z R).val, polygonLift p = u := by
  have h : coordinates u ∈ coordinateCell X.group x := mem_image_of_mem coordinates hu
  rw [← regions_cover A x] at h
  obtain ⟨R, hR⟩ := mem_iUnion.mp h
  let p : weakRegion A x (z R).val := ⟨coordinates u, (hz R).symm ▸ hR⟩
  exact ⟨R, p, coordinates_injective (coordinates_polygonLift p)⟩

private theorem coreInterior_subset_polygonUnion (z : regions A x → centers A x)
    (hz : ∀ R, weakRegion A x (z R).val = R.val)
    (F : ∀ R, ClosedMap (A := A) C (z R).property.1) :
    interior (truncatedCore D) ⊆ ⋃ R, range (F R).map := by
  intro y hy
  let s := C.compression.symm ⟨y, hy⟩
  obtain ⟨u, hu, hu'⟩ := ThinPartQuotientNullity.cell_projects_surjective
    X.group X.disjoint x (X.quotient.symm s.val)
  have hproj : X.projection u = s.val :=
    (X.projection_eq u).symm.trans
      ((congrArg X.quotient hu').trans (X.quotient.apply_symm_apply s.val))
  obtain ⟨R, p, hp⟩ := exists_polygonLift_eq z hz hu
  have hps : polygonProjection p = s.val := (congrArg X.projection hp).trans hproj
  have hpc : polygonProjection p ∈ cuffComplement c := hps.symm ▸ s.property
  have hs : (⟨polygonProjection p, hpc⟩ : cuffComplement c) = s := Subtype.ext hps
  refine mem_iUnion.mpr ⟨R, p, ?_⟩
  rw [(F R).offCuff p hpc, hs]
  exact congrArg Subtype.val (C.compression.apply_symm_apply ⟨y, hy⟩)

theorem piece_subset_core (C : CutCore D) (j : Fin C.count) : C.piece j ⊆ truncatedCore D := by
  rw [← C.piece_union]
  exact subset_iUnion C.piece j

/-- The closed polygon maps exhaust the compact core. The interior is
covered by representatives in the Dirichlet cell and the finite union
of compact polygon images is closed. -/
theorem polygonUnion_eq_core (z : regions A x → centers A x)
    (hz : ∀ R, weakRegion A x (z R).val = R.val)
    (F : ∀ R, ClosedMap (A := A) C (z R).property.1) (k : regions A x → Fin C.count)
    (hk : ∀ R, range (F R).map ⊆ C.piece (k R)) :
    (⋃ R, range (F R).map) = truncatedCore D := by
  letI regionsFinite : Finite (regions A x) := (regions_finite A x).to_subtype
  have hclosed : IsClosed (⋃ R, range (F R).map) := by
    apply isClosed_iUnion_of_finite
    intro R
    letI polygonCompact : CompactSpace (weakRegion A x (z R).val) :=
      isCompact_iff_compactSpace.mp (weakRegion_compact A x (z R).val)
    exact (isCompact_range (F R).continuous_map).isClosed
  apply le_antisymm
  · exact iUnion_subset fun R => (hk R).trans (piece_subset_core C (k R))
  · rw [← closure_coreInterior D]
    exact closure_minimal (coreInterior_subset_polygonUnion z hz F) hclosed

/-- The regions labelled by one component cover that entire compact piece. -/
theorem polygonUnion_eq_piece (z : regions A x → centers A x)
    (hz : ∀ R, weakRegion A x (z R).val = R.val)
    (F : ∀ R, ClosedMap (A := A) C (z R).property.1) (k : regions A x → Fin C.count)
    (hk : ∀ R, range (F R).map ⊆ C.piece (k R)) (j : Fin C.count) :
    (⋃ R : {R // k R = j}, range (F R.val).map) = C.piece j := by
  apply le_antisymm
  · apply iUnion_subset
    rintro ⟨R, hR⟩
    simpa only [hR] using hk R
  · intro y hy
    have h := piece_subset_core C j hy
    rw [← polygonUnion_eq_core z hz F k hk] at h
    obtain ⟨R, hR⟩ := mem_iUnion.mp h
    have hRj : k R = j := by
      by_contra hn
      exact Set.disjoint_left.mp (C.piece_disjoint hn) (hk R hR) hy
    exact mem_iUnion.mpr ⟨⟨R, hRj⟩, hR⟩

end Bolza.PaperSkeleton.BersDraft.CutMeshPolygonCover
