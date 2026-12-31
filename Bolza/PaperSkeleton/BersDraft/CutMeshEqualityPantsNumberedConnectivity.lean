/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsNumberedCellMaps
public import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsCutSlotCount
public import Bolza.TorusSideHandleDualConnected
import Bolza.TorusSideHandleDeletedInterior
import Bolza.TorusSideHandlePrimalConnected

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsNumberedConnectivity

open Set Topology Model Geodesics
open CutMeshBase CutMeshCellRealization CutMeshClosedFan CutMeshPolygonMarks
open CutMeshExistNumberedCuffCycles CutMeshExistRefinedFaces
open CutMeshExistRefinedCharacteristic CutMeshExistRefinedFaceLabels
open CutMeshEqualityPantsCutSlotCount CutMeshEqualityPantsCutSlotFibres
open CutMeshEqualityPantsNumberedCellMaps CutMeshEqualityPantsRefinedCWCells
open CutMeshEqualityPantsRefinedCWStrata CutMeshEqualityPantsRefinedSimplexSides
open CutTopologyCuffAxes CutTopologyCuffCylinder CutTopologyCutCore CutTopologyTruncation
open TorusSideHandleClosedLabels TorusSideHandleDualConnected TorusSideHandleDeletedInterior
open scoped UpperHalfPlane

variable {X : Surface} {c : Fin 3 → SimpleGeodesic X}
variable {A : CuffAxes c} {D : CuffCollars c} {x : ℍ}
variable {P : MarkedPolygonFamily A D x} {k : Fin P.core.count} {n v e f : ℕ}

/-- The ambient images of the same closed refined face maps used by the CW. -/
def numberedAmbientFace (φ : RefinedFace P k n ≃ Fin f) (q : Fin f) :
    C(FaceDomain, X.carrier) :=
  ⟨fun t => (refinedSimplexMap (φ.symm q) t).val,
    continuous_subtypeVal.comp (refinedSimplexMap (φ.symm q)).continuous⟩

private theorem slotMap_eq (φ : RefinedFace P k n ≃ Fin f) (p : Fin f × Fin 3) :
    (slotMap (numberedAmbientFace φ) p : EdgeDomain → X.carrier) =
      Subtype.val ∘ refinedSlotMap (φ.symm p.1) p.2 := by
  funext t
  exact congrArg Subtype.val (refinedSimplexMap_side (φ.symm p.1) p.2 t)

private theorem ambient_openSlot (φ : RefinedFace P k n ≃ Fin f) (p : Fin f × Fin 3) :
    openSlot (numberedAmbientFace φ) p = refinedOpenEdgeImage (φ.symm p.1) p.2 := by
  unfold openSlot
  rw [slotMap_eq, image_comp, refinedSlotMap_open_trace]
  apply subset_antisymm (image_preimage_subset _ _) ?_
  rintro y hy
  obtain ⟨u, hu, he⟩ := hy
  have hm : y ∈ P.core.piece k := by
    rw [← he]
    exact CutMeshExistPieceLabels.closedFaceMap_mem_piece P (φ.symm p.1).1 u
  exact ⟨⟨y, hm⟩, ⟨u, hu, he⟩, rfl⟩

private theorem ambient_face_piece_interior (φ : RefinedFace P k n ≃ Fin f) (q : Fin f) :
    numberedAmbientFace φ q '' positiveWeights ⊆ P.core.interior k := by
  rintro y ⟨t, ht, rfl⟩
  let S := φ.symm q
  let u := parentPoint S (refinedSimplexChart S t)
  have hu : u.val ∈ interior (faceDomain P S.1.val) :=
    interior_mono (refinedFace_region_subset S) ((refinedSimplexChart_open S t).mpr ht)
  by_contra hn
  have hp : numberedAmbientFace φ q t ∈ P.core.piece k := (refinedSimplexMap S t).property
  have h := (P.core.piece_sdiff_interior k).le
    (show numberedAmbientFace φ q t ∈ P.core.piece k \ P.core.interior k from ⟨hp, hn⟩)
  obtain ⟨a, ha⟩ := mem_iUnion.mp h
  exact parent_interior_cut_point_not_on_cuff P S.1.val hu a.val ha

private theorem ambient_face_side_disjoint (φ : RefinedFace P k n ≃ Fin f)
    (q : Fin f) (p : Fin f × Fin 3) :
    Disjoint (numberedAmbientFace φ q '' positiveWeights) (range (slotMap (numberedAmbientFace φ) p)) := by
  rw [slotMap_eq, range_comp, refinedSlotMap_closed_trace]
  apply Set.disjoint_left.mpr
  rintro y ⟨t, ht, rfl⟩ he
  let S := φ.symm q
  let U := φ.symm p.1
  have hm : numberedAmbientFace φ q t ∈
      closedFaceMap P S.1.val '' (Subtype.val ⁻¹' interior S.2.val.region) :=
    ⟨parentPoint S (refinedSimplexChart S t), (refinedSimplexChart_open S t).mpr ht, rfl⟩
  exact Set.disjoint_left.mp (cut_open_refined_face_disjoint_closed_edge P n S.2.property U.2.property
    (cyclicSlot_mem U.2.val p.2)) hm he

private theorem ambient_face_cover (φ : RefinedFace P k n ≃ Fin f) :
    P.core.interior k ⊆ ⋃ q, range (numberedAmbientFace φ q) := by
  intro y hy
  let p : P.core.piece k := ⟨y, hy.1⟩
  have hp : p ∈ ⋃ S : RefinedFace P k n, range (refinedFaceMap S) :=
    (refinedFaces_cover_piece P k n).symm.le (mem_univ p)
  obtain ⟨S, hS⟩ := mem_iUnion.mp hp
  obtain ⟨t, ht⟩ := (refinedSimplexMap_range S).symm.le hS
  refine mem_iUnion.mpr ⟨φ S, t, ?_⟩
  change (refinedSimplexMap (φ.symm (φ S)) t).val = y
  rw [φ.symm_apply_apply]
  exact congrArg Subtype.val ht

private theorem ambient_faces_disjoint (φ : RefinedFace P k n ≃ Fin f) :
    Pairwise (fun q r => Disjoint (numberedAmbientFace φ q '' positiveWeights)
      (numberedAmbientFace φ r '' positiveWeights)) := by
  intro q r hne
  apply Set.disjoint_left.mpr
  rintro _ ⟨t, ht, rfl⟩ ⟨u, hu, he⟩
  have hd : Disjoint (refinedSimplexMap (φ.symm q) '' positiveWeights)
      (refinedSimplexMap (φ.symm r) '' positiveWeights) := by
    simpa only [refinedSimplexMap_open_image] using
      refinedFace_open_disjoint P k n (φ.symm.injective.ne hne)
  exact Set.disjoint_left.mp hd ⟨t, ht, rfl⟩ ⟨u, hu, Subtype.ext he⟩

/-- The dual uses actual common open subedges of the compact cut. -/
theorem numberedRefined_dual_connected (φ : RefinedFace P k n ≃ Fin f)
    (η : refinedEdgeLabels P k n ≃ Fin e) :
    (dual (fun q => numberedRefinedSide η (φ.symm q))).Connected := by
  let G := numberedAmbientFace φ
  have hcover := ambient_face_cover φ
  have hpos := ambient_face_piece_interior φ
  have hfs := ambient_face_side_disjoint φ
  have hdense := positive_faces_dense_in_cover G hcover hpos hfs
  have hdeleted := preconnected_open_sdiff_finite X (P.core.interior_open k)
    (P.core.interior_connected k).isPreconnected (finite_range (cornerPoint G)) hdense
  have hss (p r : Fin f × Fin 3) (h : (openSlot G p ∩ openSlot G r).Nonempty) :
      openSlot G p = openSlot G r := by
    change openSlot (numberedAmbientFace φ) p = openSlot (numberedAmbientFace φ) r
    rw [ambient_openSlot, ambient_openSlot]
    have h' : (refinedOpenEdgeImage (φ.symm p.1) p.2 ∩
        refinedOpenEdgeImage (φ.symm r.1) r.2).Nonempty := by
      simpa only [G, ambient_openSlot] using h
    exact refinedOpenEdgeImage_eq_of_meeting (φ.symm p.1) (φ.symm r.1) p.2 r.2 h'
  have hconn := dual_connected_of_deleted G (P.core.interior_connected k).nonempty
    hdeleted hcover hpos (ambient_faces_disjoint φ) hfs hss
  have hgraph : dual (faceEdge G) = dual (fun q => numberedRefinedSide η (φ.symm q)) := by
    ext q r
    change (q ≠ r ∧ ∃ i j, faceEdge G q i = faceEdge G r j) ↔
      (q ≠ r ∧ ∃ i j, numberedRefinedSide η (φ.symm q) i = numberedRefinedSide η (φ.symm r) j)
    have he (i j : Fin 3) :
        faceEdge G q i = faceEdge G r j ↔
          numberedRefinedSide η (φ.symm q) i = numberedRefinedSide η (φ.symm r) j := by
      rw [faceEdge_eq_iff]
      change openSlot (numberedAmbientFace φ) (q, i) = openSlot (numberedAmbientFace φ) (r, j) ↔ _
      rw [ambient_openSlot, ambient_openSlot]
      exact ⟨fun h => congrArg η (Subtype.ext h),
        fun h => congrArg Subtype.val (η.injective h)⟩
    exact and_congr Iff.rfl (exists_congr fun i => exists_congr (he i))
  exact hgraph ▸ hconn

/-- The cyclic sides of each triangle connect its corners along a dual walk. -/
theorem numberedRefined_primal_connected (φ : RefinedFace P k n ≃ Fin f)
    (ν : refinedVertexLabels P k n ≃ Fin v) (η : refinedEdgeLabels P k n ≃ Fin e) :
    (primal (numberedRefinedEnds ν η) Finset.univ).Connected := by
  apply TorusSideHandlePrimalConnected.primal_connected_of_dual (numberedRefinedEnds ν η)
    (fun q => numberedRefinedCorner ν (φ.symm q)) (fun q => numberedRefinedSide η (φ.symm q))
    (fun q => numberedRefined_faceJoins ν η (φ.symm q)) _ (numberedRefined_dual_connected φ η)
  intro a
  obtain ⟨⟨S, i⟩, hi⟩ := (ν.symm a).property
  refine ⟨φ S, i, ?_⟩
  rw [φ.symm_apply_apply]
  exact ν.symm.injective (Subtype.ext ((numberedRefinedCorner_point ν S i).trans hi))

end Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsNumberedConnectivity
