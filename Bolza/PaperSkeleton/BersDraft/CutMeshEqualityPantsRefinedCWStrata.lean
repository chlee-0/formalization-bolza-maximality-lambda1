/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsRefinedCutIncidence
public import Bolza.PaperSkeleton.BersDraft.CutMeshExistRefinedFaces
public import Bolza.PaperSkeleton.BersDraft.CutMeshExistCharacteristic
import Bolza.PaperSkeleton.BersDraft.CutMeshExistSimplexInterval
import Mathlib.Tactic.Linarith
import Bolza.PaperSkeleton.BersDraft.CutMeshTriangleInterior

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsRefinedCWStrata

open Set Topology Model Geodesics Convexity
open CutMeshClosedFan CutMeshFaceFibres CutMeshGlobalFaceIncidence CutMeshPolygonMarks
open CutMeshTriangleBoundary CutMeshTriangleInterior CutMeshCellRealization
open CutMeshExistCharacteristic CutMeshExistRefinedFaces CutMeshExistSimplexInterval
open CutMeshExistSlotParameter CutMeshEqualityPantsEdgeInterval
open CutMeshEqualityPantsNativeHeight CutMeshEqualityPantsNativeChildSide
open CutMeshEqualityPantsNativeContact CutMeshEqualityPantsNativeDescendantContact
open CutMeshEqualityPantsNativeEdgeSupport CutMeshEqualityPantsNativeFineFan
open CutMeshEqualityPantsNativeRefinement CutMeshEqualityPantsNativeRefinementBoundary
open CutMeshEqualityPantsNativeSideConverse CutMeshEqualityPantsRefinedCutIncidence
open CutTopologyCuffAxes CutTopologyCuffCylinder CutTopologyCutCore
open ThinPartFanMeasure ThinPartTriangleSquare
open scoped UpperHalfPlane

variable {X : Surface} {c : Fin 3 → SimpleGeodesic X}
variable {A : CuffAxes c} {D : CuffCollars c} {x : ℍ}

theorem edge_disjoint_triangle_interior {T : NativeTriangle}
    (hT : determinant T.x T.y T.z ≠ 0) {a b : ℍ} (he : s(a, b) ∈ triangleEdges T) :
    Disjoint (spoke a b) (interior T.region) := by
  have hxy : Disjoint (spoke T.x T.y) (interior T.region) :=
    Set.disjoint_left.mpr (fun _ hw hi => spoke_left_not_mem_triangleInterior hT hw hi)
  have hyz : Disjoint (spoke T.y T.z) (interior T.region) :=
    Set.disjoint_left.mpr (fun _ hw hi => spoke_base_not_mem_triangleInterior hT hw hi)
  have hzx : Disjoint (spoke T.z T.x) (interior T.region) := by
    rw [spoke_symm T.z T.x]
    exact Set.disjoint_left.mpr (fun _ hw hi => spoke_right_not_mem_triangleInterior hT hw hi)
  simp only [triangleEdges, mem_insert_iff, mem_singleton_iff] at he
  rcases he with he | he | he <;> rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hxy
  · rwa [spoke_symm]
  · exact hyz
  · rwa [spoke_symm]
  · exact hzx
  · rwa [spoke_symm]

theorem vertex_not_mem_triangle_interior {T : NativeTriangle}
    (hT : determinant T.x T.y T.z ≠ 0) {w : ℍ} (hw : w ∈ vertexSet T) :
    w ∉ interior T.region := by
  simp only [vertexSet, mem_insert_iff, mem_singleton_iff] at hw
  rcases hw with rfl | rfl | rfl
  · exact spoke_left_not_mem_triangleInterior hT (spoke_left _ _)
  · exact spoke_left_not_mem_triangleInterior hT (spoke_right _ _)
  · exact spoke_right_not_mem_triangleInterior hT (spoke_right _ _)

theorem descendants_eq_of_interior_contact (n : ℕ) {T S U : NativeTriangle}
    (hT : determinant T.x T.y T.z ≠ 0) (hS : S ∈ T.descendants n) (hU : U ∈ T.descendants n)
    {w : ℍ} (hw : w ∈ interior S.region) (hv : w ∈ U.region) : S = U := by
  by_contra hne
  have hdS := NativeTriangle.descendant_det_ne hT hS
  have hm : w ∈ S.region ∩ U.region := ⟨interior_subset hw, hv⟩
  rcases distinct_descendants_contact n hT hS hU hne with h | ⟨z, h, hz, _⟩ | ⟨a, b, h, ha, _⟩
  · exact ((h ▸ hm) : w ∈ (∅ : Set ℍ)).elim
  · obtain rfl := mem_singleton_iff.mp (h ▸ hm)
    exact vertex_not_mem_triangle_interior hdS hz hw
  · exact Set.disjoint_left.mp (edge_disjoint_triangle_interior hdS ha)
      (show w ∈ spoke a b from h ▸ hm) hw

/-- Contact with an open refined face identifies the parent, the
descendant triangle, and the native point, even against a closed face. -/
theorem cut_refined_face_eq_of_interior_contact (P : MarkedPolygonFamily A D x) (n : ℕ)
    {q r : FanFace P} {S U : NativeTriangle}
    (hS : S ∈ (fanTriangle P q).descendants n) (hU : U ∈ (fanTriangle P r).descendants n)
    {u : faceDomain P q} {v : faceDomain P r}
    (hu : u.val ∈ interior S.region) (hv : v.val ∈ U.region)
    (h : closedFaceMap P q u = closedFaceMap P r v) :
    q = r ∧ S = U ∧ u.val = v.val := by
  have hi : u.val ∈ interior (faceDomain P q) :=
    interior_mono (NativeTriangle.descendant_region_subset hS) hu
  have hqr := face_eq_of_interior_contact P hi h
  have huv := faceLift_eq_of_interior_contact P hi h
  subst r
  exact ⟨rfl, descendants_eq_of_interior_contact n
    (CutMeshFanCoverage.fanTriangle_determinant_ne P q.1 q.2) hS hU hu (huv.symm ▸ hv), huv⟩

theorem cut_open_refined_face_disjoint_closed_edge (P : MarkedPolygonFamily A D x) (n : ℕ)
    {q r : FanFace P} {S U : NativeTriangle}
    (hS : S ∈ (fanTriangle P q).descendants n) (hU : U ∈ (fanTriangle P r).descendants n)
    {a b : ℍ} (he : s(a, b) ∈ triangleEdges U) :
    Disjoint (closedFaceMap P q '' (Subtype.val ⁻¹' interior S.region))
      (closedFaceMap P r '' (Subtype.val ⁻¹' spoke a b)) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨u, hu, rfl⟩ ⟨v, hv, h⟩
  obtain ⟨_, hSU, huv⟩ := cut_refined_face_eq_of_interior_contact P n hS hU hu
    (edge_spoke_subset_region he hv) h.symm
  have hdU := NativeTriangle.descendant_det_ne
    (CutMeshFanCoverage.fanTriangle_determinant_ne P r.1 r.2) hU
  have hu' : u.val ∈ interior U.region := hSU ▸ hu
  exact Set.disjoint_left.mp (edge_disjoint_triangle_interior hdU he) hv (huv ▸ hu')

theorem cut_vertex_not_mem_open_refined_face (P : MarkedPolygonFamily A D x) (n : ℕ)
    {q r : FanFace P} {S U : NativeTriangle}
    (hS : S ∈ (fanTriangle P q).descendants n) (hU : U ∈ (fanTriangle P r).descendants n)
    (v : faceDomain P r) (hv : v.val ∈ vertexSet U) :
    closedFaceMap P r v ∉ closedFaceMap P q '' (Subtype.val ⁻¹' interior S.region) := by
  rintro ⟨u, hu, h⟩
  obtain ⟨_, hSU, huv⟩ := cut_refined_face_eq_of_interior_contact P n hS hU hu
    (vertexSet_subset_region U hv) h
  have hdU := NativeTriangle.descendant_det_ne
    (CutMeshFanCoverage.fanTriangle_determinant_ne P r.1 r.2) hU
  have hu' : u.val ∈ interior U.region := hSU ▸ hu
  exact vertex_not_mem_triangle_interior hdU hv (huv ▸ hu')

section RefinedCharacteristic

variable {P : MarkedPolygonFamily A D x} {k : Fin P.core.count} {n : ℕ}

def refinedEdgeChart (s : RefinedFace P k n) {a b : ℍ} (he : s(a, b) ∈ triangleEdges s.2.val) :
    EdgeDomain ≃ₜ spoke a b :=
  edgeInterval.trans (spokeChart a b (edge_end_ne s.2.val (refinedFace_det_ne s) he))

def refinedEdgePoint (s : RefinedFace P k n) {a b : ℍ} (he : s(a, b) ∈ triangleEdges s.2.val)
    (t : EdgeDomain) : s.2.val.region :=
  ⟨(refinedEdgeChart s he t).val, edge_spoke_subset_region he (refinedEdgeChart s he t).property⟩

def refinedEdgeMap (s : RefinedFace P k n) {a b : ℍ} (he : s(a, b) ∈ triangleEdges s.2.val) :
    C(EdgeDomain, P.core.piece k) :=
  ⟨refinedFaceMap s ∘ refinedEdgePoint s he,
    (refinedFaceMap s).continuous.comp
      ((continuous_subtypeVal.comp (refinedEdgeChart s he).continuous).subtype_mk _)⟩

private theorem refinedEdgePoint_open (s : RefinedFace P k n) {a b : ℍ}
    (he : s(a, b) ∈ triangleEdges s.2.val) {t : EdgeDomain} (ht : t ∈ positiveWeights) :
    (refinedEdgePoint s he t).val ∈ openSpoke a b := by
  change (spokeChart a b (edge_end_ne s.2.val (refinedFace_det_ne s) he)
    (edgeInterval t)).val ∈ openSpoke a b
  apply (spokeChart_open a b _ (edgeInterval t)).mpr
  rw [edgeInterval_val]
  have h₀ := ht 0
  have h₁ := ht 1
  exact ⟨h₁, by linarith only [h₀, t.total_fin_two]⟩

theorem exists_refinedEdgeCharacteristic (s : RefinedFace P k n) {a b : ℍ}
    (he : s(a, b) ∈ triangleEdges s.2.val) :
    Nonempty (Characteristic 1 (refinedEdgeMap s he '' positiveWeights)
      (range (refinedEdgeMap s he)) (refinedEdgeMap s he '' positiveWeightsᶜ)) := by
  obtain ⟨E, hE⟩ := exists_simplexInterval
  refine exists_characteristic E positiveWeights hE (refinedEdgeMap s he)
    (refinedEdgeMap s he).continuous ?_
  intro t ht u hc
  apply (refinedEdgeChart s he).injective
  apply Subtype.ext
  exact refined_edge_open_fibre P n s.2.property he
    (u := parentPoint s (refinedEdgePoint s he t))
    (v := parentPoint s (refinedEdgePoint s he u))
    (refinedEdgePoint_open s he ht) (refinedEdgeChart s he u).property (congrArg Subtype.val hc)

end RefinedCharacteristic

end Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsRefinedCWStrata
