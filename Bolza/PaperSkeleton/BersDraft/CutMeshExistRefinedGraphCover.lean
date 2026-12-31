/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutMeshExistDeckGraphLocality
public import Bolza.PaperSkeleton.BersDraft.CutMeshExistRefinedProjection
import Bolza.PaperSkeleton.ClosedGeodesicsLoops
import Bolza.PaperSkeleton.Straightening.Simplicity

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshExistRefinedGraphCover

open Set Metric Topology Model Geodesics
open ClosedGeodesicsLoops (projection_continuous)
open Straightening.Simplicity (projection_eq_iff_deck)
open CutMeshClosedFan CutMeshPolygonMarks CutMeshFaceFibres
open CutMeshExistRefinedFaces CutMeshExistRefinedProjection CutMeshExistDeckGraphLocality
open CutMeshEqualityPantsNativeRefinement
open CutTopologyCuffAxes CutTopologyCuffCylinder CutTopologyCutCore CutTopologyCutPieces
open CutTopologyTruncation
open ThinPartNativeDirichlet ThinPartTriangleSquare
open scoped UpperHalfPlane

variable {X : Surface} {c : Fin 3 → SimpleGeodesic X}
variable {A : CuffAxes c} {D : CuffCollars c} {o : ℍ}
variable {P : MarkedPolygonFamily A D o} {k : Fin P.core.count} {n : ℕ}

def refinedGraph (s : RefinedFace P k n) (g : X.group) : Set (ℍ × X.carrier) :=
  developedGraph s.2.val.region (fun u => (refinedFaceMap s u).val) g

theorem refinedGraph_native_mem {s : RefinedFace P k n} {g : X.group} {u : ℍ} {y : X.carrier}
    (h : (u, y) ∈ refinedGraph s g) : u ∈ (g : ℍ ≃ᵢ ℍ) '' s.2.val.region := by
  obtain ⟨v, hv⟩ := h
  exact ⟨v.val, v.property, congrArg Prod.fst hv⟩

theorem exists_refinedGraph_along_chart (P : MarkedPolygonFamily A D o) (k : Fin P.core.count) (n : ℕ)
    {B : Set ℍ} (F : B → X.carrier) (hF : Continuous F) (z : B) :
    ∃ r > 0, ∀ u : B, u.val ∈ ball z.val r → ∀ (s : RefinedFace P k n) (g : X.group),
      (u.val, F u) ∈ refinedGraph s g → (z.val, F z) ∈ refinedGraph s g := by
  letI facesFinite := refinedFace_finite P k n
  exact exists_developedGraph_along_chart X.disjoint o
    (fun s : RefinedFace P k n => s.2.val.region) (fun s u => (refinedFaceMap s u).val)
    (fun s => triangle_compact s.2.val.x s.2.val.y s.2.val.z)
    (fun s u hu => faceLift_mem_cell P s.1.val (parentPoint s ⟨u, hu⟩))
    (fun s => continuous_subtypeVal.comp (refinedFaceMap s).continuous) F hF z

theorem refinedFace_projection_eq_of_compression (s : RefinedFace P k n) (w : s.2.val.region)
    (y : cuffComplement c) (h : (refinedFaceMap s w).val = (P.core.compression y).val) :
    X.projection w.val = y.val := by
  have he : closedFaceMap P s.1.val (parentPoint s w) = (P.core.compression y).val := h
  have hi : closedFaceMap P s.1.val (parentPoint s w) ∈ interior (truncatedCore D) := by
    rw [he]
    exact (P.core.compression y).property
  have hoff : X.projection w.val ∈ cuffComplement c :=
    faceMap_interior_projects_offCuff P s.1.val (parentPoint s w) hi
  have hcomp := (faceMap_offCuff P s.1.val (parentPoint s w) hoff).symm.trans he
  exact congrArg Subtype.val (P.core.compression.injective (Subtype.ext hcomp))

theorem exists_refinedGraph_at_compressed (P : MarkedPolygonFamily A D o) (k : Fin P.core.count)
    (n : ℕ) (u : ℍ) (hu : X.projection u ∈ cuffComplement c)
    (hk : (P.core.compression ⟨X.projection u, hu⟩).val ∈ P.core.piece k) :
    ∃ (s : RefinedFace P k n) (g : X.group),
      (u, (P.core.compression ⟨X.projection u, hu⟩).val) ∈ refinedGraph s g := by
  let y : cuffComplement c := ⟨X.projection u, hu⟩
  let p : P.core.piece k := ⟨(P.core.compression y).val, hk⟩
  have hp : p ∈ ⋃ s : RefinedFace P k n, range (refinedFaceMap s) :=
    (refinedFaces_cover_piece P k n).symm.le (mem_univ p)
  obtain ⟨s, w, hw⟩ := mem_iUnion.mp hp
  have he : X.projection w.val = X.projection u :=
    refinedFace_projection_eq_of_compression s w y (congrArg Subtype.val hw)
  obtain ⟨g, hg⟩ := (projection_eq_iff_deck X _ _).mp he
  exact ⟨s, g, w, Prod.ext hg (congrArg Subtype.val hw)⟩

/-- The actual interior of the geodesic cut is covered near a lifted point
by developed descendants through the same marked cut point. -/
theorem exists_refinedInterior_developed_cover (P : MarkedPolygonFamily A D o)
    (k : Fin P.core.count) (n : ℕ) (z : ℍ) (hz : X.projection z ∈ side P.core k) :
    ∃ (hy : X.projection z ∈ cuffComplement c) (r : ℝ), 0 < r ∧
      ∀ u ∈ ball z r, ∃ (s : RefinedFace P k n) (g : X.group),
        (z, (P.core.compression ⟨X.projection z, hy⟩).val) ∈ refinedGraph s g ∧
        u ∈ (g : ℍ ≃ᵢ ℍ) '' s.2.val.region := by
  let B := X.projection ⁻¹' side P.core k
  have hB : IsOpen B := (side_open P.core k).preimage (projection_continuous X)
  have hs : side P.core k ⊆ cuffComplement c := by
    intro y hy
    exact (side_union P.core).le (mem_iUnion.mpr ⟨k, hy⟩)
  let l (u : B) : cuffComplement c := ⟨X.projection u.val, hs u.property⟩
  let F (u : B) := (P.core.compression (l u)).val
  have hF : Continuous F := continuous_subtypeVal.comp (P.core.compression.continuous.comp
    (((projection_continuous X).comp continuous_subtypeVal).subtype_mk _))
  obtain ⟨ε, hε, hnear⟩ := exists_refinedGraph_along_chart P k n F hF ⟨z, hz⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hB z hz
  refine ⟨hs hz, min ε δ, lt_min hε hδ, fun u hu => ?_⟩
  have huδ : u ∈ B := hball (ball_subset_ball (min_le_right _ _) hu)
  have huε : u ∈ ball z ε := ball_subset_ball (min_le_left _ _) hu
  have huSide : X.projection u ∈ side P.core k := huδ
  have huClosed : X.projection u ∈ cuffComplement c ∩
      ⋃ s : RefinedFace P k n, X.projection '' s.2.val.region :=
    (side_eq_projected_descendants P k n).le huSide
  obtain ⟨s, w, hw, he⟩ := mem_iUnion.mp huClosed.2
  let t : s.2.val.region := ⟨w, hw⟩
  obtain ⟨g, hg⟩ := (projection_eq_iff_deck X _ _).mp he
  have hwOff : X.projection w ∈ cuffComplement c := by
    rw [he]
    exact hs huSide
  have hmap : (refinedFaceMap s t).val = F ⟨u, huδ⟩ :=
    (faceMap_offCuff P s.1.val (parentPoint s t) hwOff).trans
      (congrArg (fun v : cuffComplement c => (P.core.compression v).val) (Subtype.ext he))
  have hgraph : (u, F ⟨u, huδ⟩) ∈ refinedGraph s g := ⟨t, Prod.ext hg hmap⟩
  exact ⟨s, g, hnear ⟨u, huδ⟩ huε s g hgraph, refinedGraph_native_mem hgraph⟩

end Bolza.PaperSkeleton.BersDraft.CutMeshExistRefinedGraphCover
