/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutMeshExistSlotReparametrization
public import Bolza.PaperSkeleton.BersDraft.CutMeshExistSimplexBoundary
import Bolza.PaperSkeleton.BersDraft.CutMeshExistSlotBoundaryLabels
import Bolza.PaperSkeleton.BersDraft.CutMeshExistSlotTransport
import Bolza.PaperSkeleton.BersDraft.CutMeshFaceFibres
import Mathlib.Topology.Separation.Hausdorff

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshExistSlotAttaching

open Set Model Geodesics Convexity
open CutMeshCellRealization CutMeshClosedFan CutMeshFaceFibres CutMeshFaceSlots
open CutMeshExistFaceParameter CutMeshExistSlotBoundaryLabels CutMeshExistSlotParameter
open CutMeshExistSlotReparametrization CutMeshExistSlotTransport CutMeshExistSlotClosure
open CutMeshExistSimplexBoundary CutMeshPolygonMarks CutMeshRadialSlotImages
open CutTopologyCuffAxes CutTopologyCuffCylinder CutTopologyTruncation
open scoped UpperHalfPlane

variable {X : Surface} {c : Fin 3 → SimpleGeodesic X}
variable {A : CuffAxes c} {D : CuffCollars c} {x : ℍ}

/-- Two contacting open slots have identical attaching maps after transport
of the entire closed edge parameter, including both ends. -/
theorem exists_slotHomeomorph_of_contact (P : MarkedPolygonFamily A D x)
    {q r : FanFace P} {i j : Fin 3}
    (h : (openSlotImage P q i ∩ openSlotImage P r j).Nonempty) :
    ∃ E : EdgeDomain ≃ₜ EdgeDomain,
      (∀ t, E t ∈ positiveWeights ↔ t ∈ positiveWeights) ∧
      (∀ t, fanSlotMap P q i t = fanSlotMap P r j (E t)) := by
  obtain ⟨_, ⟨u, hu, huy⟩, ⟨v, hv, hvy⟩⟩ := h
  have he : closedFaceMap P q u = closedFaceMap P r v := huy.trans hvy.symm
  obtain ⟨g, _, hslots⟩ := openSlots_transport_of_contact P (q := q) (r := r) (i := i) (j := j)
    (u := u) (v := v) hu hv he
  let H := (g : ℍ ≃ᵢ ℍ).toHomeomorph
  obtain ⟨E, hval, hpos⟩ := exists_slotReparametrization P q r i j H hslots
  refine ⟨E, hpos, ?_⟩
  have hagree : EqOn (fanSlotMap P q i) (fanSlotMap P r j ∘ E) positiveWeights := by
    intro t ht
    let p := slotPoint P q i t
    let s := slotPoint P r j (E t)
    have hp : p.val ∈ openFaceSlot P q i := (slotChart_open P q i t).mpr ht
    have hs : s.val ∈ openFaceSlot P r j :=
      (slotChart_open P r j (E t)).mpr ((hpos t).mpr ht)
    change closedFaceMap P q p = closedFaceMap P r s
    apply (closedFaceMap_eq_iff_deck_and_boundary P q r p s).mpr
    refine ⟨⟨g, (hval t).symm⟩, fun a => ?_⟩
    calc
      closedFaceMap P q p ∈ boundary D a ↔ closedFaceMap P q u ∈ boundary D a :=
        (openSlot_boundary_label_iff P (q := q) (i := i) (u := u) (v := p) hu hp a).symm
      _ ↔ closedFaceMap P r v ∈ boundary D a := by rw [he]
      _ ↔ closedFaceMap P r s ∈ boundary D a :=
        openSlot_boundary_label_iff P (q := r) (i := j) (u := v) (v := s) hv hs a
  intro t
  exact hagree.closure (fanSlotMap P q i).continuous
    ((fanSlotMap P r j).continuous.comp E.continuous) (edgePositive_dense t)

/-- Each face slot can be attached to any chosen representative of its
open-edge class with the standard simplex parameters. -/
theorem exists_faceSideHomeomorph (P : MarkedPolygonFamily A D x)
    {q r : FanFace P} {i j : Fin 3} (h : openSlotImage P q i = openSlotImage P r j) :
    ∃ E : EdgeDomain ≃ₜ EdgeDomain,
      (∀ t, E t ∈ positiveWeights ↔ t ∈ positiveWeights) ∧
      (∀ t, fanSimplexMap P q (StdSimplex.map (sideCorner i) t) = fanSlotMap P r j (E t)) := by
  obtain ⟨y, hy⟩ := openSlotImage_nonempty P q i
  have hy' : y ∈ openSlotImage P r j := h ▸ hy
  obtain ⟨E, hpos, hmap⟩ := exists_slotHomeomorph_of_contact P (q := q) (r := r) (i := i) (j := j)
    ⟨y, hy, hy'⟩
  exact ⟨E, hpos, fun t => (fanSimplexMap_side P q i t).trans (hmap t)⟩

end Bolza.PaperSkeleton.BersDraft.CutMeshExistSlotAttaching
