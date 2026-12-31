/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutMeshExistNumberedBoundaryAngles
public import Bolza.PaperSkeleton.BersDraft.CutMeshExistRefinedSidePatches
public import Bolza.PaperSkeleton.BersDraft.CutMeshSideData
public import Bolza.PaperSkeleton.BersDraft.CutMeshExistCycleVertexTrace

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshExistNumberedPatchFields

open Set Topology MeasureTheory Model Geodesics Convexity
open CutMeshBase CutMeshCellRealization CutMeshIncidenceCounts CutMeshPolygonMarks
open CutMeshExistRefinedFaces CutMeshExistRefinedFaceLabels CutMeshExistRefinedCharacteristic
open CutMeshExistRefinedSidePatches CutMeshExistRefinedPatchTrace
open CutMeshExistNumberedCuffCycles CutMeshExistNumberedVertexCovers
open CutMeshExistNumberedInteriorAngles CutMeshExistNumberedBoundaryAngles
open CutMeshExistCycleVertexTrace
open CutTopologyCuffAxes CutTopologyCuffCylinder CutTopologyCutCore CutTopologyCutPieces CutTopologyCWInputs
open CutTopologyTriangleProjection CutTopologyTruncation
open scoped UpperHalfPlane BigOperators

variable {X : Surface} {c : Fin 3 → SimpleGeodesic X}
variable {A : CuffAxes c} {D : CuffCollars c} {o : ℍ}
variable {P : MarkedPolygonFamily A D o} {k : Fin P.core.count} {n f v e : ℕ}

/-- The four analytic fields at one common depth, numbered by precisely
the face and vertex equivalences used in the finite CW construction. -/
theorem exists_numbered_patch_fields (P : MarkedPolygonFamily A D o) :
    ∃ n : ℕ, ∀ (k : Fin P.core.count) (f v : ℕ)
      (φ : RefinedFace P k n ≃ Fin f) (ν : refinedVertexLabels P k n ≃ Fin v),
      ∃ patch : Fin f → TrianglePatch X,
        (∀ q, (patch q).face =ᵐ[Model.volume X]
          compressionTrace P.core (refinedSimplexMap (φ.symm q) '' positiveWeights)) ∧
        (Pairwise fun q r => AEDisjoint (Model.volume X) (patch q).face (patch r).face) ∧
        (side P.core k =ᵐ[Model.volume X] ⋃ q, (patch q).face) ∧
        (∀ a : Fin v,
          letI boundaryDecidable := Classical.propDecidable (∃ b : Fin 3 × Bool, (ν.symm a).val ∈ boundary D b)
          (∑ p ∈ (Finset.univ : Finset (Fin f × Fin 3)).filter
            (fun p => numberedRefinedCorner ν (φ.symm p.1) p.2 = a),
            (patch p.1).angle p.2) =
            if ∃ b : Fin 3 × Bool, (ν.symm a).val ∈ boundary D b then Real.pi else 2 * Real.pi) := by
  obtain ⟨d, h⟩ := exists_refined_side_patches P
  refine ⟨d, fun k f v φ ν => ?_⟩
  obtain ⟨patch, hvertices, htrace, hdisjoint, hcover⟩ := h k
  letI facesFinite := refinedFace_finite P k d
  refine ⟨fun q => patch (φ.symm q), fun q => htrace (φ.symm q),
    fun _ _ hne => hdisjoint (φ.symm.injective.ne hne), ?_, ?_⟩
  · have he : (⋃ q, (patch (φ.symm q)).face) = ⋃ s, (patch s).face :=
      φ.symm.surjective.iUnion_comp (fun q => (patch q).face)
    rw [he]
    exact hcover
  · intro a
    have hsum := sum_filtered_corners_eq_occurrences φ.symm (numberedRefinedCorner ν)
      (fun q => numberedRefinedCorner ν (φ.symm q)) (fun _ _ => rfl) a
      (fun q i => (patch q).angle i)
    exact hsum.trans (numbered_angle_sum ν a patch hvertices hdisjoint)

/-- The signed boundary classification of the finite CW numbering
converts its geometric angle field to the literal mesh predicate. -/
theorem mesh_boundary_angle_of_signed_boundary {b : ℕ} (M : SurfaceMesh v e f b)
    (φ : RefinedFace P k n ≃ Fin f) (ν : refinedVertexLabels P k n ≃ Fin v)
    (hcorner : ∀ q i, M.corner q i = numberedRefinedCorner ν (φ.symm q) i)
    (hboundary : ∀ a : Fin v, a ∈ boundaryVertices M ↔
      ∃ b : Fin 3 × Bool, (ν.symm a).val ∈ boundary D b)
    (patch : Fin f → TrianglePatch X) (a : Fin v)
    (hangle : (∑ p ∈ (Finset.univ : Finset (Fin f × Fin 3)).filter
        (fun p => numberedRefinedCorner ν (φ.symm p.1) p.2 = a), (patch p.1).angle p.2) =
        @ite ℝ (∃ b : Fin 3 × Bool, (ν.symm a).val ∈ boundary D b)
          (Classical.propDecidable (∃ b : Fin 3 × Bool, (ν.symm a).val ∈ boundary D b))
          Real.pi (2 * Real.pi)) :
    (∑ p ∈ (Finset.univ : Finset (Fin f × Fin 3)).filter
      (fun p => M.corner p.1 p.2 = a), (patch p.1).angle p.2) =
      if a ∈ boundaryVertices M then Real.pi else 2 * Real.pi := by
  letI boundaryDecidable := Classical.propDecidable (∃ b : Fin 3 × Bool, (ν.symm a).val ∈ boundary D b)
  have hslots :
      (Finset.univ : Finset (Fin f × Fin 3)).filter (fun p => M.corner p.1 p.2 = a) =
      Finset.univ.filter (fun p : Fin f × Fin 3 => numberedRefinedCorner ν (φ.symm p.1) p.2 = a) := by
    ext p
    simp only [Finset.mem_filter, hcorner]
  rw [hslots]
  by_cases hb : a ∈ boundaryVertices M
  · simpa only [if_pos hb, if_pos ((hboundary a).mp hb)] using hangle
  · simpa only [if_neg hb, if_neg (fun h => hb ((hboundary a).mpr h))] using hangle

/-- Read the boundary vertex classification from closed numbered
cuff traces and the actual three-cuff corner labels. -/
theorem numbered_boundaryVertices_iff_cuff (φ : RefinedFace P k n ≃ Fin f)
    (ν : refinedVertexLabels P k n ≃ Fin v) (K : PieceCW P.core k)
    (M : SurfaceMesh v e f (P.core.boundaryCount k)) (R : CellRealization K.complex M)
    (hface : ∀ q, R.faceMap q = refinedSimplexMap (φ.symm q))
    (hcorner : ∀ q i, M.corner q i = numberedRefinedCorner ν (φ.symm q) i)
    (hcuffTrace : ∀ i, (⋃ j, range (fun t : EdgeDomain => (R.edgeMap ((M.cycle i).edge j) t).val)) =
      boundary D (cuffLabel P k i).val) (a : Fin v) :
    a ∈ boundaryVertices M ↔ ∃ b : Fin 3 × Bool, (ν.symm a).val ∈ boundary D b := by
  have hpoint : (R.vertexPoint a).val = (ν.symm a).val := by
    obtain ⟨⟨s, i⟩, he⟩ := (ν.symm a).property
    change refinedCornerImage s i = (ν.symm a).val at he
    let q := φ s
    have hq : φ.symm q = s := φ.symm_apply_apply s
    have hc : M.corner q i = a := (hcorner q i).trans (ν.symm.injective (Subtype.ext
      ((numberedRefinedCorner_point ν (φ.symm q) i).trans
        ((congrArg (fun s' : RefinedFace P k n => refinedCornerImage s' i) hq).trans he))))
    have hv := R.faceVertex q i
    rw [hface q, hc, hq] at hv
    exact (congrArg Subtype.val hv).symm.trans he
  rw [boundaryVertices_iff_cycle_trace R]
  constructor
  · rintro ⟨i, hi⟩
    obtain ⟨j, t, ht⟩ := mem_iUnion.mp hi
    exact ⟨(cuffLabel P k i).val, (hcuffTrace i).le
      (mem_iUnion.mpr ⟨j, t, (congrArg Subtype.val ht).trans hpoint⟩)⟩
  · rintro ⟨b, hb⟩
    have hbp : (ν.symm a).val ∈ P.core.piece (P.core.incident b) := P.core.boundary_subset_piece b hb
    have hbk : P.core.incident b = k := by
      by_contra hn
      exact Set.disjoint_left.mp (P.core.piece_disjoint hn) hbp (hpoint ▸ (R.vertexPoint a).property)
    let i := (cuffLabel P k).symm ⟨b, hbk⟩
    have he : (cuffLabel P k i).val = b := congrArg Subtype.val ((cuffLabel P k).apply_symm_apply ⟨b, hbk⟩)
    have h : (ν.symm a).val ∈ ⋃ j, range (fun t : EdgeDomain => (R.edgeMap ((M.cycle i).edge j) t).val) :=
      (hcuffTrace i).symm.le (he.symm ▸ hb)
    obtain ⟨j, t, ht⟩ := mem_iUnion.mp h
    exact ⟨i, mem_iUnion.mpr ⟨j, t, Subtype.ext (ht.trans hpoint.symm)⟩⟩

/-- The literal trace, disjointness, cover and angle fields for the
finite CW constructor with the refined face and cuff numbering. -/
theorem exists_numbered_cw_patch_fields (P : MarkedPolygonFamily A D o) :
    ∃ n : ℕ, ∀ (k : Fin P.core.count) (f v e : ℕ)
      (φ : RefinedFace P k n ≃ Fin f) (ν : refinedVertexLabels P k n ≃ Fin v)
      (K : PieceCW P.core k) (M : SurfaceMesh v e f (P.core.boundaryCount k))
      (R : CellRealization K.complex M),
      (∀ q, R.faceMap q = refinedSimplexMap (φ.symm q)) →
      (∀ q i, M.corner q i = numberedRefinedCorner ν (φ.symm q) i) →
      (∀ i, (⋃ j, range (fun t : EdgeDomain => (R.edgeMap ((M.cycle i).edge j) t).val)) =
        boundary D (cuffLabel P k i).val) →
      ∃ patch : Fin f → TrianglePatch X,
        (∀ q, (patch q).face =ᵐ[Model.volume X]
          compressionTrace P.core (R.faceMap q '' positiveWeights)) ∧
        (Pairwise fun q r => AEDisjoint (Model.volume X) (patch q).face (patch r).face) ∧
        (side P.core k =ᵐ[Model.volume X] ⋃ q, (patch q).face) ∧
        (∀ a : Fin v,
          (∑ p ∈ (Finset.univ : Finset (Fin f × Fin 3)).filter
            (fun p => M.corner p.1 p.2 = a), (patch p.1).angle p.2) =
            if a ∈ boundaryVertices M then Real.pi else 2 * Real.pi) := by
  obtain ⟨n, hn⟩ := exists_numbered_patch_fields P
  refine ⟨n, fun k f v e φ ν K M R hface hcorner hcuffTrace => ?_⟩
  obtain ⟨patch, htrace, hdis, hcover, hangle⟩ := hn k f v φ ν
  refine ⟨patch, fun q => ?_, hdis, hcover, fun a => ?_⟩
  · rw [hface q]
    exact htrace q
  · exact mesh_boundary_angle_of_signed_boundary M φ ν hcorner
      (numbered_boundaryVertices_iff_cuff φ ν K M R hface hcorner hcuffTrace) patch a (hangle a)

end Bolza.PaperSkeleton.BersDraft.CutMeshExistNumberedPatchFields
