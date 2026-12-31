/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutMeshExistRefinedCuffArcs
public import Bolza.PaperSkeleton.BersDraft.CutMeshExistNativeSubedges
import Bolza.PaperSkeleton.BersDraft.CutMeshExistPieceGeometry
import Bolza.PaperSkeleton.BersDraft.CutMeshExistBoundaryArcTopology
import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsNativeMidpoint

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshExistRefinedCuffDisjoint

open Set Topology Model Geodesics
open CutMeshPolygonMarks CutMeshClosedFan CutMeshFaceSlots CutMeshTriangleBoundary
open CutMeshExistBoundaryStrata CutMeshExistSlotClosure CutMeshExistSlotParameter
open CutMeshExistPieceGeometry CutMeshExistPieceLabels CutMeshExistBoundaryArcTopology
open CutMeshExistRefinedCuffArcs CutMeshExistNativeSubedges CutMeshRadialSlotImages
open ThinPartFanMeasure ThinPartNativeHalfspaces
open HyperellipticMidpoint CutMeshEqualityPantsNativeMidpoint
open CutTopologyCuffAxes CutTopologyCuffCylinder CutTopologyCutCore CutTopologyTruncation
open scoped UpperHalfPlane

variable {X : Surface} {c : Fin 3 → SimpleGeodesic X}
variable {A : CuffAxes c} {D : CuffCollars c} {o : ℍ}
variable {P : MarkedPolygonFamily A D o} {a : Fin 3 × Bool} {n : ℕ}

theorem endpoints_ne (e : RefinedCuffEdge P a n) : first e ≠ last e :=
  refined_subedge_ne n (faceSlot_endpoint_ne P e.1.val 1) (endpointPair_mem e)

theorem openCuffSubedge_subset_base (e : RefinedCuffEdge P a n) :
    openCuffSubedge e ⊆ CutMeshRadialSlotImages.openSlotImage P e.1.val 1 := by
  rintro _ ⟨t, ht, rfl⟩
  exact ⟨subedgePoint e t, refined_openSpoke_subset n (endpointPair_mem e) ht, rfl⟩

private theorem parent_base_open_fiber (P : MarkedPolygonFamily A D o) (q : CuffBase P a)
    {u v : faceDomain P q.val} (hu : u.val ∈ openFaceSlot P q.val 1)
    (hv : v.val ∈ faceSlot P q.val 1) (he : closedFaceMap P q.val u = closedFaceMap P q.val v) :
    u.val = v.val := by
  let s : PieceSlot P (P.core.incident a) := (⟨q.val, cuffBase_component P q⟩, 1)
  have hu' := (openFaceSlot_eq_sdiff P q.val 1).le hu
  obtain ⟨t, ht⟩ := (slotChart P q.val 1).surjective ⟨u.val, hu'.1⟩
  obtain ⟨w, hw⟩ := (slotChart P q.val 1).surjective ⟨v.val, hv⟩
  have hut : slotPoint P q.val 1 t = u :=
    Subtype.ext (congrArg (fun z : faceSlot P q.val 1 => z.val) ht)
  have hvw : slotPoint P q.val 1 w = v :=
    Subtype.ext (congrArg (fun z : faceSlot P q.val 1 => z.val) hw)
  have hpos := (slotChart_open P q.val 1 t).mp (by
    change (slotPoint P q.val 1 t).val ∈ openFaceSlot P q.val 1
    rwa [hut])
  have hEq : pieceSlotMap P s t = pieceSlotMap P s w := by
    apply Subtype.ext
    change closedFaceMap P q.val (slotPoint P q.val 1 t) =
      closedFaceMap P q.val (slotPoint P q.val 1 w)
    rwa [hut, hvw]
  have htw := pieceSlot_open_fiber P s hpos w hEq
  exact congrArg (fun z : faceDomain P q.val => z.val) (hut.symm.trans
    ((congrArg (slotPoint P q.val 1) htw).trans hvw))

private theorem open_base_disjoint_other_closed (P : MarkedPolygonFamily A D o)
    {a : Fin 3 × Bool} {q r : CuffBase P a} (hqr : q ≠ r) :
    Disjoint (openSlotImage P q.val 1) (closedSlotImage P r.val 1) := by
  rw [closedSlotImage_eq_union P r.val 1]
  apply Set.disjoint_left.mpr
  intro y hy hr
  rcases hr with hr | hr
  · exact Set.disjoint_left.mp (cuffBase_openImages_disjoint P a hqr) hy hr
  · have hc : y ∈ cutVertices P :=
      (pair_subset (cuffBase_first_mem_vertices P r).1 (cuffBase_last_mem_vertices P r).1) hr
    exact Set.disjoint_left.mp (openSlot_disjoint_cutVertices P q.val 1) hy hc

/-- Distinct refined edges on a signed cuff have no contact between
the open part of one and the closed trace of the other. -/
theorem openCuffSubedge_disjoint_other_closed {e f : RefinedCuffEdge P a n} (hef : e ≠ f) :
    Disjoint (openCuffSubedge e) (closedCuffSubedge f) := by
  by_cases hparent : e.1 = f.1
  · obtain ⟨q, u⟩ := e
    obtain ⟨r, v⟩ := f
    change q = r at hparent
    subst r
    let e : RefinedCuffEdge P a n := ⟨q, u⟩
    let f : RefinedCuffEdge P a n := ⟨q, v⟩
    have hne : s(first e, last e) ≠ s(first f, last f) := by
      intro h
      have hval : u.val = v.val := (endpointPair e).symm.trans (h.trans (endpointPair f))
      exact hef (congrArg (Sigma.mk q) (Subtype.ext hval))
    apply Set.disjoint_left.mpr
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy⟩
    have hbase : (subedgePoint e x).val ∈ openFaceSlot P q.val 1 :=
      refined_openSpoke_subset n (endpointPair_mem e) hx
    have heq : x.val = y.val :=
      parent_base_open_fiber P q hbase (subedge_on_base f y.property) hy.symm
    have hclosed : x.val ∈ spoke (first f) (last f) := heq.symm ▸ y.property
    exact Set.disjoint_left.mp
      (refined_openSpoke_disjoint_spoke n (faceSlot_endpoint_ne P q.val 1)
        (endpointPair_mem e) (endpointPair_mem f) hne) hx hclosed
  · exact (open_base_disjoint_other_closed P hparent).mono
      (openCuffSubedge_subset_base e) (closedCuffSubedge_subset_base f)

def startPoint (e : RefinedCuffEdge P a n) : spoke (first e) (last e) :=
  ⟨first e, ⟨0, le_rfl, zero_le_one, by simp⟩⟩

def endPoint (e : RefinedCuffEdge P a n) : spoke (first e) (last e) :=
  ⟨last e, ⟨1, zero_le_one, le_rfl, by simp⟩⟩

theorem closedCuffSubedge_eq_union (e : RefinedCuffEdge P a n) :
    closedCuffSubedge e = openCuffSubedge e ∪ {subedgeMap e (startPoint e), subedgeMap e (endPoint e)} := by
  ext z
  constructor
  · rintro ⟨t, rfl⟩
    by_cases ht : t.val ∈ ({first e, last e} : Set ℍ)
    · right
      simp only [mem_insert_iff, mem_singleton_iff] at ht ⊢
      exact ht.imp (fun h => congrArg (subedgeMap e) (Subtype.ext h))
        (fun h => congrArg (subedgeMap e) (Subtype.ext h))
    · exact Or.inl ⟨t, (openSpoke_eq_sdiff (endpoints_ne e)).symm.le ⟨t.property, ht⟩, rfl⟩
  · rintro (⟨t, _, rfl⟩ | ht)
    · exact mem_range_self t
    · have h : subedgeMap e (startPoint e) ∈ closedCuffSubedge e := mem_range_self _
      have h' : subedgeMap e (endPoint e) ∈ closedCuffSubedge e := mem_range_self _
      exact pair_subset h h' ht

theorem openCuffSubedge_disjoint_own_ends (e : RefinedCuffEdge P a n) :
    Disjoint (openCuffSubedge e) {subedgeMap e (startPoint e), subedgeMap e (endPoint e)} := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨t, ht, rfl⟩ ht'
  have hbase : (subedgePoint e t).val ∈ openFaceSlot P e.1.val 1 :=
    refined_openSpoke_subset n (endpointPair_mem e) ht
  have hn := ((openSpoke_eq_sdiff (endpoints_ne e)).le ht).2
  simp only [mem_insert_iff, mem_singleton_iff] at ht' hn
  rcases ht' with ht' | ht'
  · exact hn (Or.inl (parent_base_open_fiber P e.1 hbase
      (subedge_on_base e (startPoint e).property) ht'))
  · exact hn (Or.inr (parent_base_open_fiber P e.1 hbase
      (subedge_on_base e (endPoint e).property) ht'))

theorem openCuffSubedge_nonempty (e : RefinedCuffEdge P a n) : (openCuffSubedge e).Nonempty := by
  let m : spoke (first e) (last e) :=
    ⟨midpoint (first e) (last e), midpoint_mem_spoke _ _⟩
  obtain ⟨r, hr, hr', hm⟩ := midpoint_affine (first e) (last e)
  have h : m.val ∈ openSpoke (first e) (last e) := by
    change coordinates m.val ∈ openSegment ℝ (coordinates (first e)) (coordinates (last e))
    rw [openSegment_eq_image]
    exact ⟨r, ⟨hr, hr'⟩, hm.symm⟩
  exact ⟨subedgeMap e m, m, h, rfl⟩

end Bolza.PaperSkeleton.BersDraft.CutMeshExistRefinedCuffDisjoint
