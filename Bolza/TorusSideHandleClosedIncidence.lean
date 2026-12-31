/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.TorusSideHandleClosedReparam
import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsEdgeInterval
import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsSimplexSides
import Mathlib.Tactic.FinCases

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.TorusSideHandleClosedIncidence

open Set Topology Convexity
open PaperSkeleton.BersDraft.CutMeshBase PaperSkeleton.BersDraft.CutMeshCellRealization
open PaperSkeleton.BersDraft.CutMeshEqualityPantsEdgeInterval (edge_homeomorph_vertex)
open PaperSkeleton.BersDraft.CutMeshEqualityPantsSimplexSides (side_map_injective)
open TorusSideHandleClosedLabels TorusSideHandleClosedReparam

variable {Y : Type} [TopologicalSpace Y] {f : ℕ}

def edgeMap (G : Fin f → C(FaceDomain, Y)) (a : Fin (Nat.card (EdgeLabel G))) : C(EdgeDomain, Y) :=
  slotMap G (edgeRepresentative G a)

def edgeCorner (G : Fin f → C(FaceDomain, Y)) (a : Fin (Nat.card (EdgeLabel G))) (j : Fin 2) :
    Fin (Nat.card (VertexLabel G)) :=
  corner G (edgeRepresentative G a).1 (sideCorner (edgeRepresentative G a).2 j)

def ends (G : Fin f → C(FaceDomain, Y)) (a : Fin (Nat.card (EdgeLabel G))) :
    Sym2 (Fin (Nat.card (VertexLabel G))) :=
  s(edgeCorner G a 0, edgeCorner G a 1)

theorem edgeVertex (G : Fin f → C(FaceDomain, Y)) (a : Fin (Nat.card (EdgeLabel G))) (j : Fin 2) :
    edgeMap G a (StdSimplex.single j) = vertexPoint G (edgeCorner G a j) := by
  let r := edgeRepresentative G a
  change G r.1 (StdSimplex.map (sideCorner r.2) (StdSimplex.single j)) =
    vertexPoint G (corner G r.1 (sideCorner r.2 j))
  rw [StdSimplex.map_single, vertexPoint_corner]

theorem slotMap_injective (G : Fin f → C(FaceDomain, Y)) (hG : ∀ q, Function.Injective (G q))
    (p : Fin f × Fin 3) : Function.Injective (slotMap G p) :=
  (hG p.1).comp (side_map_injective p.2)

theorem edgeMap_injective (G : Fin f → C(FaceDomain, Y)) (hG : ∀ q, Function.Injective (G q))
    (a : Fin (Nat.card (EdgeLabel G))) : Function.Injective (edgeMap G a) :=
  slotMap_injective G hG (edgeRepresentative G a)

theorem mem_edgeSlots_iff_openSlot (G : Fin f → C(FaceDomain, Y))
    (a : Fin (Nat.card (EdgeLabel G))) (p : Fin f × Fin 3) :
    p ∈ edgeSlots (faceEdge G) a ↔ openSlot G p = ((edgeNumber G).symm a).val := by
  rw [mem_edgeSlots]
  have hs : ((edgeNumber G).symm (faceEdge G p.1 p.2)).val = openSlot G p := by
    rw [faceEdge, Equiv.symm_apply_apply]
  rw [← hs]
  exact ⟨fun h => congrArg (fun i => ((edgeNumber G).symm i).val) h,
    fun h => (edgeNumber G).symm.injective (Subtype.ext h)⟩

variable [T2Space Y]

private theorem exists_faceSide (G : Fin f → C(FaceDomain, Y)) (hG : ∀ q, Function.Injective (G q))
    (q : Fin f) (i : Fin 3) :
    ∃ E : EdgeDomain ≃ₜ EdgeDomain, ∀ t,
      G q (StdSimplex.map (sideCorner i) t) = edgeMap G (faceEdge G q i) (E t) := by
  exact exists_closed_slot_reparam (slotMap G (q, i)) (edgeMap G (faceEdge G q i))
    (slotMap_injective G hG (q, i)) (edgeMap_injective G hG (faceEdge G q i)) (openSlot_faceEdge G q i).symm

@[no_expose] def edgeParameter (G : Fin f → C(FaceDomain, Y)) (hG : ∀ q, Function.Injective (G q))
    (q : Fin f) (i : Fin 3) : EdgeDomain ≃ₜ EdgeDomain :=
  (exists_faceSide G hG q i).choose

theorem faceSide (G : Fin f → C(FaceDomain, Y)) (hG : ∀ q, Function.Injective (G q))
    (q : Fin f) (i : Fin 3) (t : EdgeDomain) :
    G q (StdSimplex.map (sideCorner i) t) = edgeMap G (faceEdge G q i) (edgeParameter G hG q i t) := by
  unfold edgeParameter
  exact (exists_faceSide G hG q i).choose_spec t

private theorem endpoint_order (E : EdgeDomain ≃ₜ EdgeDomain) :
    (E (StdSimplex.single 0) = StdSimplex.single 0 ∧ E (StdSimplex.single 1) = StdSimplex.single 1) ∨
    (E (StdSimplex.single 0) = StdSimplex.single 1 ∧ E (StdSimplex.single 1) = StdSimplex.single 0) := by
  obtain ⟨u, hu⟩ := edge_homeomorph_vertex E 0
  obtain ⟨v, hv⟩ := edge_homeomorph_vertex E 1
  have hne : u ≠ v := by
    intro he
    have h := hu.trans ((congrArg (StdSimplex.single (R := ℝ) (X := Fin 2)) he).trans hv.symm)
    exact (zero_ne_one : (0 : Fin 2) ≠ 1) (StdSimplex.single_injective (E.injective h))
  fin_cases u <;> fin_cases v <;> first
    | exact (hne rfl).elim
    | exact Or.inl ⟨hu, hv⟩
    | exact Or.inr ⟨hu, hv⟩

/-- Both slots give the same unordered edge endpoints, even when
the attaching map reverses the order. -/
theorem faceJoins (G : Fin f → C(FaceDomain, Y)) (hG : ∀ q, Function.Injective (G q))
    (q : Fin f) (i : Fin 3) :
    ends G (faceEdge G q i) = s(corner G q i, corner G q (i + 1)) := by
  let E := edgeParameter G hG q i
  have hEnd (s d : Fin 2) (h : E (StdSimplex.single s) = StdSimplex.single d) :
      edgeCorner G (faceEdge G q i) d = corner G q (sideCorner i s) := by
    apply vertexPoint_injective G
    rw [← edgeVertex G (faceEdge G q i) d, vertexPoint_corner G q (sideCorner i s), ← h]
    simpa only [StdSimplex.map_single] using (faceSide G hG q i (StdSimplex.single s)).symm
  have h0 : sideCorner i 0 = i := by simp [sideCorner]
  have h1 : sideCorner i 1 = i + 1 := by simp [sideCorner]
  change s(edgeCorner G (faceEdge G q i) 0, edgeCorner G (faceEdge G q i) 1) =
    s(corner G q i, corner G q (i + 1))
  rcases endpoint_order E with ⟨hu, hv⟩ | ⟨hu, hv⟩
  · apply Sym2.eq_iff.mpr
    exact Or.inl ⟨by simpa only [h0] using hEnd 0 0 hu, by simpa only [h1] using hEnd 1 1 hv⟩
  · apply Sym2.eq_iff.mpr
    exact Or.inr ⟨by simpa only [h1] using hEnd 1 0 hv, by simpa only [h0] using hEnd 0 1 hu⟩

end Bolza.TorusSideHandleClosedIncidence
