/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutMeshExistRefinedGraphCover
public import Bolza.PaperSkeleton.BersDraft.CutMeshExistRefinedFaceLabels
public import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsNativeHeight
import all Bolza.PaperSkeleton.BersDraft.CutTopologyCutPieces
import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsNativeDescendantContact
import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsNativeRefinedVertex
import Bolza.PaperSkeleton.BersDraft.CutMeshGlobalFaceIncidence
import Bolza.PaperSkeleton.BersDraft.CutTopologyPolygonCollarSign
import Mathlib.Tactic.FinCases

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshExistParentInteriorVertex

open Set Metric Topology Model Geodesics Convexity
open CutMeshClosedFan CutMeshFaceFibres CutMeshFanCoverage CutMeshGlobalFaceIncidence
open CutMeshCellRealization CutMeshPolygonMarks CutMeshTriangleBoundary
open CutMeshExistRefinedFaces CutMeshExistRefinedFaceLabels CutMeshExistRefinedCharacteristic
open CutMeshExistRefinedGraphCover
open CutMeshExistRefinedProjection (faceMap_offCuff)
open CutMeshEqualityPantsNativeFineFan CutMeshEqualityPantsNativeRefinement
open CutMeshEqualityPantsNativeHeight CutMeshEqualityPantsNativeChildSide
open CutMeshEqualityPantsNativeDescendantContact CutMeshEqualityPantsNativeSideConverse
open CutMeshEqualityPantsNativeRefinedVertex
open CutTopologyCuffAxes CutTopologyCuffCylinder CutTopologyCutCore CutTopologyCutPieces
open CutTopologyPolygonCollarSign
open ThinPartAmbientCharts ThinPartTriangleSquare
open scoped UpperHalfPlane

variable {X : Surface} {c : Fin 3 → SimpleGeodesic X}
variable {A : CuffAxes c} {D : CuffCollars c} {o : ℍ}
variable {P : MarkedPolygonFamily A D o} {k : Fin P.core.count} {n : ℕ}

/-- Corner occurrences are indexed before quotienting at a cut vertex. -/
abbrev RefinedCornerFiber (P : MarkedPolygonFamily A D o) (k : Fin P.core.count) (n : ℕ)
    (y : X.carrier) :=
  {p : RefinedFace P k n × Fin 3 // refinedCornerImage p.1 p.2 = y}

def cornerParentPoint (s : RefinedFace P k n) (i : Fin 3) : faceDomain P s.1.val :=
  parentPoint s (refinedSimplexChart s (StdSimplex.single i))

theorem cornerParentPoint_val (s : RefinedFace P k n) (i : Fin 3) :
    (cornerParentPoint s i).val = nativeCorner s.2.val i :=
  refinedSimplexChart_corner s i

theorem nativeCorner_mem_vertexSet (T : NativeTriangle) (i : Fin 3) : nativeCorner T i ∈ vertexSet T := by
  fin_cases i
  · exact mem_insert _ _
  · exact mem_insert_of_mem _ (mem_insert _ _)
  · exact mem_insert_of_mem _ (mem_insert_of_mem _ (mem_singleton _))

private theorem vertexSet_exists_nativeCorner (T : NativeTriangle) {z : ℍ} (hz : z ∈ vertexSet T) :
    ∃ i : Fin 3, nativeCorner T i = z := by
  simp only [vertexSet, mem_insert_iff, mem_singleton_iff] at hz
  rcases hz with h | h | h
  · exact ⟨0, h.symm⟩
  · exact ⟨1, h.symm⟩
  · exact ⟨2, h.symm⟩

theorem nativeCorner_injective {T : NativeTriangle} (hd : determinant T.x T.y T.z ≠ 0) :
    Function.Injective (nativeCorner T) := by
  obtain ⟨h₀, h₁, h₂⟩ := ThinPartTriangleDirections.determinant_vertices T.x T.y T.z hd
  intro i j h
  fin_cases i <;> fin_cases j <;> first
    | rfl
    | exact (h₀ h).elim
    | exact (h₀ h.symm).elim
    | exact (h₁ h).elim
    | exact (h₁ h.symm).elim
    | exact (h₂ h).elim
    | exact (h₂ h.symm).elim

/-- A native parent subdivision has no hanging vertex relative to another
closed descendant of the same depth. -/
theorem descendant_vertex_of_region_contact {T S U : NativeTriangle} (hT : determinant T.x T.y T.z ≠ 0)
    (hS : S ∈ T.descendants n) (hU : U ∈ T.descendants n)
    {z : ℍ} (hz : z ∈ vertexSet S) (hu : z ∈ U.region) : z ∈ vertexSet U := by
  by_cases h : S = U
  · exact h ▸ hz
  have hm : z ∈ S.region ∩ U.region := ⟨vertexSet_subset_region S hz, hu⟩
  rcases distinct_descendants_contact n hT hS hU h with h | ⟨w, h, _, hw⟩ | ⟨p, q, h, hS', hU'⟩
  · exact ((h.le hm) : z ∈ (∅ : Set ℍ)).elim
  · exact (mem_singleton_iff.mp (h.le hm)).symm ▸ hw
  · have hd := NativeTriangle.descendant_det_ne hT hS
    have hnot := vertex_not_mem_open_edge S hd hz hS'
    have hpq : z ∈ ({p, q} : Set ℍ) := by
      by_contra hne
      exact hnot ((openSpoke_eq_sdiff (edge_end_ne S hd hS')).symm.le ⟨h.le hm, hne⟩)
    obtain ⟨hp, hq⟩ := edge_vertices hU'
    exact pair_subset hp hq hpq

theorem cornerFiber_same_lift (s : RefinedFace P k n) (i : Fin 3)
    (h : nativeCorner s.2.val i ∈ interior (faceDomain P s.1.val))
    (p : RefinedCornerFiber P k n (refinedCornerImage s i)) :
    p.val.1.1.val = s.1.val ∧ nativeCorner p.val.1.2.val p.val.2 = nativeCorner s.2.val i := by
  have he : closedFaceMap P s.1.val (cornerParentPoint s i) =
      closedFaceMap P p.val.1.1.val (cornerParentPoint p.val.1 p.val.2) := p.property.symm
  have hi : (cornerParentPoint s i).val ∈ interior (faceDomain P s.1.val) := by
    rw [cornerParentPoint_val]
    exact h
  have h₁ := face_eq_of_interior_contact P hi he
  have h₂ := faceLift_eq_of_interior_contact P hi he
  rw [cornerParentPoint_val, cornerParentPoint_val] at h₂
  exact ⟨h₁.symm, h₂.symm⟩

/-- At an actual cut vertex in the interior of an original fan face,
the incident refined corner occurrences give a full native neighborhood. -/
theorem exists_parentInteriorCorner_cover (s : RefinedFace P k n) (i : Fin 3)
    (hz : nativeCorner s.2.val i ∈ interior (faceDomain P s.1.val)) :
    ∃ r > 0, ∀ u ∈ ball (nativeCorner s.2.val i) r,
      ∃ p : RefinedCornerFiber P k n (refinedCornerImage s i), u ∈ p.val.1.2.val.region := by
  let z := nativeCorner s.2.val i
  have hi : (cornerParentPoint s i).val ∈ interior (faceDomain P s.1.val) := by
    rw [cornerParentPoint_val]
    exact hz
  have hoff' := projection_mem_cuffComplement_of_coordinates_mem_interior (P.center s.1.val.1).property.1
    (coordinates_mem_regionInterior_of_mem_faceInterior P s.1.val hi)
  have hoff : X.projection z ∈ cuffComplement c := by
    rw [cornerParentPoint_val] at hoff'
    exact hoff'
  have hy' := faceMap_offCuff P s.1.val (cornerParentPoint s i) hoff'
  have hy : refinedCornerImage s i = (P.core.compression ⟨X.projection z, hoff⟩).val := by
    change closedFaceMap P s.1.val (cornerParentPoint s i) = _
    exact hy'.trans (congrArg (fun a : cuffComplement c => (P.core.compression a).val)
      (Subtype.ext (congrArg X.projection (cornerParentPoint_val s i))))
  have hpiece : (P.core.compression ⟨X.projection z, hoff⟩).val ∈ P.core.piece k := by
    rw [← hy]
    exact (refinedSimplexMap s (StdSimplex.single i)).property
  have hside : X.projection z ∈ side P.core k :=
    ⟨⟨X.projection z, hoff⟩, ⟨hpiece, (P.core.compression ⟨X.projection z, hoff⟩).property⟩, rfl⟩
  obtain ⟨_, r, hr, hcover⟩ := exists_refinedInterior_developed_cover P k n z hside
  refine ⟨r, hr, fun u hu => ?_⟩
  obtain ⟨t, g, hg, hu'⟩ := hcover u hu
  obtain ⟨w, hw⟩ := hg
  have hwz : (g : ℍ ≃ᵢ ℍ) w.val = z := congrArg Prod.fst hw
  have hwcut : (refinedFaceMap t w).val = refinedCornerImage s i := (congrArg Prod.snd hw).trans hy.symm
  have he : closedFaceMap P s.1.val (cornerParentPoint s i) =
      closedFaceMap P t.1.val (parentPoint t w) := hwcut.symm
  have hparent : t.1.val = s.1.val := (face_eq_of_interior_contact P hi he).symm
  have hlift := faceLift_eq_of_interior_contact P hi he
  rw [cornerParentPoint_val] at hlift
  have hzw : z = w.val := hlift
  have hg1 : g = 1 := localDisjoint_free X.group X.disjoint g z
    ((congrArg (g : ℍ ≃ᵢ ℍ) hzw).trans hwz)
  have hzT : z ∈ t.2.val.region := hzw.symm ▸ w.property
  have ht : t.2.val ∈ (fanTriangle P s.1.val).descendants n :=
    (congrArg (fun q : FanFace P => (fanTriangle P q).descendants n) hparent).le t.2.property
  have hT := fanTriangle_determinant_ne P s.1.val.1 s.1.val.2
  obtain ⟨j, hj⟩ := vertexSet_exists_nativeCorner t.2.val
    (descendant_vertex_of_region_contact hT s.2.property ht (nativeCorner_mem_vertexSet s.2.val i) hzT)
  have hjcut : refinedCornerImage t j = refinedCornerImage s i :=
    (refinedCornerImage_eq t j (parentPoint t w) (hj.trans hzw)).trans hwcut
  refine ⟨⟨(t, j), hjcut⟩, ?_⟩
  simpa only [hg1, OneMemClass.coe_one, IsometryEquiv.coe_one, image_id] using hu'

end Bolza.PaperSkeleton.BersDraft.CutMeshExistParentInteriorVertex
