/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsNativeEdgeRefinement
public import Bolza.PaperSkeleton.BersDraft.CutMeshExistSlotAttaching
public import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsNativeRefinementBoundary
public import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsNativeFineFan
public import Bolza.PaperSkeleton.BersDraft.CutMeshRadialSlotImages
import Bolza.PaperSkeleton.BersDraft.CutMeshExistSlotBoundaryLabels
import Bolza.PaperSkeleton.BersDraft.CutMeshExistSlotTransport
import Bolza.PaperSkeleton.BersDraft.CutMeshFaceFibres
import Mathlib.Tactic.FinCases

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsNativeSlotRefinement

open Set Topology Convexity Model Geodesics
open ThinPartNativeHalfspaces
open CutMeshPolygonMarks CutMeshClosedFan CutMeshFaceSlots CutMeshFaceFibres
open CutMeshRadialSlotImages
open CutMeshCellRealization CutMeshExistCorners CutMeshExistSlotParameter
open CutMeshExistSlotReparametrization CutMeshExistSlotTransport CutMeshExistSlotBoundaryLabels
open CutMeshEqualityPantsEdgeInterval CutMeshEqualityPantsNativeEdgeRefinement
open CutMeshEqualityPantsNativeRefinement CutMeshEqualityPantsNativeRefinementBoundary
open CutMeshEqualityPantsNativeFineFan
open CutTopologyCuffAxes CutTopologyCuffCylinder CutTopologyTruncation
open scoped UpperHalfPlane

variable {X : Surface} {c : Fin 3 → SimpleGeodesic X}
variable {A : CuffAxes c} {D : CuffCollars c} {o : ℍ}

private theorem closed_slot_deck_parameter (P : MarkedPolygonFamily A D o)
    {q r : FanFace P} {i j : Fin 3}
    (h : (openSlotImage P q i ∩ openSlotImage P r j).Nonempty) :
    ∃ (g : X.group) (E : EdgeDomain ≃ₜ EdgeDomain),
      (∀ t, (slotChart P r j (E t)).val = (g : ℍ ≃ᵢ ℍ) (slotChart P q i t).val) ∧
      (∀ t, fanSlotMap P q i t = fanSlotMap P r j (E t)) := by
  obtain ⟨_, ⟨u, hu, huy⟩, ⟨v, hv, hvy⟩⟩ := h
  have he : closedFaceMap P q u = closedFaceMap P r v := huy.trans hvy.symm
  obtain ⟨g, _, hslots⟩ := openSlots_transport_of_contact P (q := q) (r := r) (i := i) (j := j)
    (u := u) (v := v) hu hv he
  obtain ⟨E, hval, hpos⟩ :=
    exists_slotReparametrization P q r i j (g : ℍ ≃ᵢ ℍ).toHomeomorph hslots
  refine ⟨g, E, hval, ?_⟩
  have hagree : EqOn (fanSlotMap P q i) (fanSlotMap P r j ∘ E) positiveWeights := by
    intro t ht
    let p := slotPoint P q i t
    let s := slotPoint P r j (E t)
    have hp : p.val ∈ openFaceSlot P q i := (slotChart_open P q i t).mpr ht
    have hs : s.val ∈ openFaceSlot P r j := (slotChart_open P r j (E t)).mpr ((hpos t).mpr ht)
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

private theorem slotChart_endpoint_zero (P : MarkedPolygonFamily A D o) (q : FanFace P) (i : Fin 3) :
    (slotChart P q i (StdSimplex.single 0)).val = faceCorner P q i := by
  apply coordinates_injective
  rw [slotChart_coordinates]
  simp [StdSimplex.weights_single, Finsupp.single_apply]

private theorem slotChart_endpoint_one (P : MarkedPolygonFamily A D o) (q : FanFace P) (i : Fin 3) :
    (slotChart P q i (StdSimplex.single 1)).val = faceCorner P q (i + 1) := by
  apply coordinates_injective
  rw [slotChart_coordinates]
  simp [StdSimplex.weights_single, Finsupp.single_apply]

private theorem edge_vertex_orientation (E : EdgeDomain ≃ₜ EdgeDomain) :
    (E (StdSimplex.single 0) = StdSimplex.single 0 ∧ E (StdSimplex.single 1) = StdSimplex.single 1) ∨
    (E (StdSimplex.single 0) = StdSimplex.single 1 ∧ E (StdSimplex.single 1) = StdSimplex.single 0) := by
  obtain ⟨u, hu⟩ := edge_homeomorph_vertex E 0
  obtain ⟨v, hv⟩ := edge_homeomorph_vertex E 1
  have hne : u ≠ v := by
    intro he
    have heq := hu.trans ((congrArg (StdSimplex.single (R := ℝ) (X := Fin 2)) he).trans hv.symm)
    exact (zero_ne_one : (0 : Fin 2) ≠ 1) (StdSimplex.single_injective (E.injective heq))
  fin_cases u <;> fin_cases v <;> first
    | exact (hne rfl).elim
    | exact Or.inl ⟨hu, hv⟩
    | exact Or.inr ⟨hu, hv⟩

theorem refined_fan_slot_is_descendant_edge (P : MarkedPolygonFamily A D o)
    (q : FanFace P) (i : Fin 3) (n : ℕ) {e : Sym2 ℍ}
    (he : e ∈ edgePairs n (faceCorner P q i) (faceCorner P q (i + 1))) :
    ∃ S ∈ (fanTriangle P q).descendants n, e ∈ triangleEdges S := by
  apply edgePairs_on_descendants n (fanTriangle P q) _ he
  fin_cases i
  · exact mem_insert _ _
  · exact mem_insert_of_mem _ (mem_insert _ _)
  · exact mem_insert_of_mem _ (mem_insert_of_mem _ (mem_singleton _))

/-- The actual cut images of the unordered endpoint pairs of a refined slot. -/
def projectedSlotPairs (P : MarkedPolygonFamily A D o) (q : FanFace P) (i : Fin 3)
    (n : ℕ) : Set (Sym2 X.carrier) :=
  {v | ∃ s t : EdgeDomain,
    s((slotChart P q i s).val, (slotChart P q i t).val) ∈
      edgePairs n (faceCorner P q i) (faceCorner P q (i + 1)) ∧
    s(fanSlotMap P q i s, fanSlotMap P q i t) = v}

/-- The original closed-slot parameter identifies exactly the refined
unordered endpoint pairs, with the same attaching values. -/
theorem exists_refined_slot_pairing (P : MarkedPolygonFamily A D o)
    {q r : FanFace P} {i j : Fin 3} (n : ℕ)
    (h : (openSlotImage P q i ∩ openSlotImage P r j).Nonempty) :
    ∃ E : EdgeDomain ≃ₜ EdgeDomain,
      (∀ t, fanSlotMap P q i t = fanSlotMap P r j (E t)) ∧
      ∀ s t : EdgeDomain,
        s((slotChart P q i s).val, (slotChart P q i t).val) ∈
            edgePairs n (faceCorner P q i) (faceCorner P q (i + 1)) ↔
          s((slotChart P r j (E s)).val, (slotChart P r j (E t)).val) ∈
            edgePairs n (faceCorner P r j) (faceCorner P r (j + 1)) := by
  obtain ⟨g, E, hval, hmap⟩ := closed_slot_deck_parameter P h
  let G : ℍ ≃ᵢ ℍ := g
  let Q := edgePairs n (faceCorner P q i) (faceCorner P q (i + 1))
  let R := edgePairs n (faceCorner P r j) (faceCorner P r (j + 1))
  have he : Sym2.map G '' Q = R := by
    change Sym2.map G '' edgePairs n _ _ = edgePairs n _ _
    rw [edgePairs_image]
    have hx := hval (StdSimplex.single 0)
    have hy := hval (StdSimplex.single 1)
    rw [slotChart_endpoint_zero] at hx
    rw [slotChart_endpoint_one] at hy
    rcases edge_vertex_orientation E with ⟨h₀, h₁⟩ | ⟨h₀, h₁⟩
    · rw [h₀, slotChart_endpoint_zero] at hx
      rw [h₁, slotChart_endpoint_one] at hy
      rw [← hx, ← hy]
    · rw [h₀, slotChart_endpoint_one] at hx
      rw [h₁, slotChart_endpoint_zero] at hy
      rw [← hx, ← hy, edgePairs_comm]
  have inj : Function.Injective (Sym2.map G) := by
    have hleft : Function.LeftInverse (Sym2.map G.symm) (Sym2.map G) := by
      intro v
      refine Sym2.inductionOn v ?_
      intro a b
      simp only [Sym2.map_mk, IsometryEquiv.symm_apply_apply]
    exact hleft.injective
  refine ⟨E, hmap, fun s t => ?_⟩
  let u : Sym2 ℍ := s((slotChart P q i s).val, (slotChart P q i t).val)
  have hparam :
      s((slotChart P r j (E s)).val, (slotChart P r j (E t)).val) = Sym2.map G u := by
    simp only [hval s, hval t, G, u, Sym2.map_mk]
  change u ∈ Q ↔
    s((slotChart P r j (E s)).val, (slotChart P r j (E t)).val) ∈ R
  rw [hparam, ← he]
  constructor
  · exact fun hu => ⟨u, hu, rfl⟩
  · rintro ⟨w, hw, h⟩
    have hwu : w = u := inj h
    rwa [← hwu]

/-- At every common refinement depth, the two copies of a paired slot
give the same subedge endpoint pairs in the cut. -/
theorem projectedSlotPairs_eq_of_contact (P : MarkedPolygonFamily A D o)
    {q r : FanFace P} {i j : Fin 3} (n : ℕ)
    (h : (openSlotImage P q i ∩ openSlotImage P r j).Nonempty) :
    projectedSlotPairs P q i n = projectedSlotPairs P r j n := by
  obtain ⟨E, hmap, hpair⟩ := exists_refined_slot_pairing P n h
  ext v
  constructor
  · rintro ⟨s, t, hp, hv⟩
    exact ⟨E s, E t, (hpair s t).mp hp, by rwa [← hmap s, ← hmap t]⟩
  · rintro ⟨s, t, hp, hv⟩
    obtain ⟨s, rfl⟩ := E.surjective s
    obtain ⟨t, rfl⟩ := E.surjective t
    exact ⟨s, t, (hpair s t).mpr hp, by rwa [hmap s, hmap t]⟩

end Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsNativeSlotRefinement
