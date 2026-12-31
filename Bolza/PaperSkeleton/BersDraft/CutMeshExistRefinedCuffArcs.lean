/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutMeshExistSignedCycles
public import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsNativeSlotRefinement

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshExistRefinedCuffArcs

open Set Topology Model Geodesics
open CutMeshPolygonMarks CutMeshClosedFan CutMeshFaceSlots CutMeshTriangleBoundary
open CutMeshExistBoundaryStrata CutMeshExistSignedCycles CutMeshExistSlotClosure CutMeshExistCorners
open CutMeshEqualityPantsNativeEdgeRefinement CutMeshEqualityPantsNativeRefinementBoundary
open CutMeshEqualityPantsNativeSlotRefinement CutMeshEqualityPantsNativeFineFan
open ThinPartFanMeasure
open CutTopologyCuffAxes CutTopologyCuffCylinder CutTopologyTruncation
open scoped UpperHalfPlane

variable {X : Surface} {c : Fin 3 → SimpleGeodesic X}
variable {A : CuffAxes c} {D : CuffCollars c} {o : ℍ}

/-- Refined signed boundary edges retain the unique parent cuff base and
the native unordered subedge within it. -/
abbrev RefinedCuffEdge (P : MarkedPolygonFamily A D o) (a : Fin 3 × Bool) (n : ℕ) :=
  Σ q : CuffBase P a, edgePairs n (faceCorner P q.val 1) (faceCorner P q.val 2)

variable {P : MarkedPolygonFamily A D o} {a : Fin 3 × Bool} {n : ℕ}

theorem refinedCuffEdge_finite (P : MarkedPolygonFamily A D o) (a : Fin 3 × Bool) (n : ℕ) :
    Finite (RefinedCuffEdge P a n) := by
  letI basesFinite : Finite (CuffBase P a) := cuffBase_finite P a
  letI subedgesFinite (q : CuffBase P a) :
      Finite (edgePairs n (faceCorner P q.val 1) (faceCorner P q.val 2)) :=
    (edgePairs_finite n _ _).to_subtype
  infer_instance

private theorem exists_endpoints (e : Sym2 ℍ) : ∃ p q : ℍ, s(p,q) = e :=
  Sym2.inductionOn e fun p q => ⟨p, q, rfl⟩

@[no_expose] def first (e : RefinedCuffEdge P a n) : ℍ := Classical.choose (exists_endpoints e.2.val)

@[no_expose] def last (e : RefinedCuffEdge P a n) : ℍ :=
  Classical.choose (Classical.choose_spec (exists_endpoints e.2.val))

theorem endpointPair (e : RefinedCuffEdge P a n) : s(first e, last e) = e.2.val :=
  Classical.choose_spec (Classical.choose_spec (exists_endpoints e.2.val))

theorem endpointPair_mem (e : RefinedCuffEdge P a n) :
    s(first e, last e) ∈ edgePairs n (faceCorner P e.1.val 1) (faceCorner P e.1.val 2) := by
  rw [endpointPair e]
  exact e.2.property

theorem subedge_on_base (e : RefinedCuffEdge P a n) :
    spoke (first e) (last e) ⊆ faceSlot P e.1.val 1 :=
  fun u hu => (edgePairs_cover n _ _).le ⟨first e, last e, endpointPair_mem e, hu⟩

def subedgePoint (e : RefinedCuffEdge P a n) (t : spoke (first e) (last e)) :
    faceDomain P e.1.val :=
  ⟨t.val, faceSlot_subset_faceDomain P e.1.val 1 (subedge_on_base e t.property)⟩

def subedgeMap (e : RefinedCuffEdge P a n) : C(spoke (first e) (last e), X.carrier) :=
  ⟨closedFaceMap P e.1.val ∘ subedgePoint e, (closedFaceMap_continuous P e.1.val).comp
    (continuous_subtypeVal.subtype_mk _)⟩

def closedCuffSubedge (e : RefinedCuffEdge P a n) : Set X.carrier := range (subedgeMap e)

def openCuffSubedge (e : RefinedCuffEdge P a n) : Set X.carrier :=
  subedgeMap e '' (Subtype.val ⁻¹' openSpoke (first e) (last e))

theorem closedCuffSubedge_subset_base (e : RefinedCuffEdge P a n) :
    closedCuffSubedge e ⊆ closedSlotImage P e.1.val 1 := by
  rintro _ ⟨t, rfl⟩
  exact ⟨subedgePoint e t, subedge_on_base e t.property, rfl⟩

theorem closedCuffSubedge_compact (e : RefinedCuffEdge P a n) : IsCompact (closedCuffSubedge e) := by
  letI compactSpoke : CompactSpace (spoke (first e) (last e)) :=
    isCompact_iff_compactSpace.mp (spoke_compact _ _)
  exact isCompact_range (subedgeMap e).continuous

theorem closedCuffSubedges_cover (P : MarkedPolygonFamily A D o) (a : Fin 3 × Bool) (n : ℕ) :
    (⋃ e : RefinedCuffEdge P a n, closedCuffSubedge e) = boundary D a := by
  apply le_antisymm (iUnion_subset fun e =>
    (closedCuffSubedge_subset_base e).trans (cuffBase_closed_subset_boundary P e.1))
  intro y hy
  obtain ⟨C⟩ := exists_signedBoundaryCycle P a
  obtain ⟨i, u, hu, huy⟩ := mem_iUnion.mp (C.trace.symm.le hy)
  let q := C.base i
  have hslot : u.val ∈ spoke (faceCorner P q.val 1) (faceCorner P q.val 2) := hu
  obtain ⟨p, r, hpr, hs⟩ := (edgePairs_cover n _ _).symm.le hslot
  let e : RefinedCuffEdge P a n := ⟨q, ⟨s(p,r), hpr⟩⟩
  have he : s(first e, last e) = s(p,r) := endpointPair e
  have hs' : u.val ∈ spoke (first e) (last e) := by
    rcases Sym2.eq_iff.mp he with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · rwa [h₁, h₂]
    · rw [h₁, h₂, spoke_symm r p]
      exact hs
  exact mem_iUnion.mpr ⟨e, ⟨u.val, hs'⟩, huy⟩

/-- Every boundary subedge is a side of a descendant at this same depth. -/
theorem cuffSubedge_is_descendant_edge (e : RefinedCuffEdge P a n) :
    ∃ T ∈ (fanTriangle P e.1.val).descendants n, e.2.val ∈ triangleEdges T :=
  refined_fan_slot_is_descendant_edge P e.1.val 1 n e.2.property

end Bolza.PaperSkeleton.BersDraft.CutMeshExistRefinedCuffArcs
