/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutMeshCellRealization
import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsSimplexSides
import Mathlib.SetTheory.Cardinal.Finite

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.TorusTwoHoledCutSimplexLabels

open Set Topology Convexity
open PaperSkeleton.BersDraft.CutMeshCellRealization
open PaperSkeleton.BersDraft.CutMeshEqualityPantsSimplexSides (side_map_injective)

variable {Y : Type} [TopologicalSpace Y] {f : ℕ}

/-- A slot is one side of one closed simplex. Different occurrences can
have the same open edge image. -/
abbrev Slot (f : ℕ) := Fin f × Fin 3

def slotMap (face : Fin f → C(FaceDomain, Y)) (p : Slot f) : C(EdgeDomain, Y) :=
  (face p.1).comp
    ⟨StdSimplex.map (sideCorner p.2), StdSimplex.continuous_map (R := ℝ) (sideCorner p.2)⟩

theorem slotMap_vertex (face : Fin f → C(FaceDomain, Y)) (p : Slot f) (i : Fin 2) :
    slotMap face p (StdSimplex.single i) = face p.1 (StdSimplex.single (sideCorner p.2 i)) := by
  change face p.1 (StdSimplex.map (sideCorner p.2) (StdSimplex.single i)) = _
  rw [StdSimplex.map_single]

theorem slotMap_injective (face : Fin f → C(FaceDomain, Y))
    (hinj : ∀ q, Function.Injective (face q)) (p : Slot f) :
    Function.Injective (slotMap face p) :=
  (hinj p.1).comp (side_map_injective p.2)

def cornerImage (face : Fin f → C(FaceDomain, Y)) (p : Slot f) : Y :=
  face p.1 (StdSimplex.single p.2)

def openEdge (face : Fin f → C(FaceDomain, Y)) (p : Slot f) : Set Y :=
  slotMap face p '' positiveWeights

abbrev Vertex (face : Fin f → C(FaceDomain, Y)) := range (cornerImage face)

abbrev Edge (face : Fin f → C(FaceDomain, Y)) := range (openEdge face)

/-- A numbering labels vertices by their actual points and edges by
their actual open images. It is independent of a choice of slot order. -/
structure Numbering (face : Fin f → C(FaceDomain, Y)) where
  v : ℕ
  e : ℕ
  vertex : Vertex face ≃ Fin v
  edge : Edge face ≃ Fin e

theorem exists_numbering (face : Fin f → C(FaceDomain, Y)) : Nonempty (Numbering face) := by
  letI vertexFinite : Finite (Vertex face) := (finite_range (cornerImage face)).to_subtype
  letI edgeFinite : Finite (Edge face) := (finite_range (openEdge face)).to_subtype
  exact ⟨⟨Nat.card (Vertex face), Nat.card (Edge face), Finite.equivFin _, Finite.equivFin _⟩⟩

variable {face : Fin f → C(FaceDomain, Y)}

def vertexPoint (N : Numbering face) (i : Fin N.v) : Y := (N.vertex.symm i).val

theorem vertexPoint_injective (N : Numbering face) : Function.Injective (vertexPoint N) :=
  fun _ _ h => N.vertex.symm.injective (Subtype.ext h)

def corner (N : Numbering face) (q : Fin f) (i : Fin 3) : Fin N.v :=
  N.vertex ⟨cornerImage face (q, i), mem_range_self (q, i)⟩

theorem corner_point (N : Numbering face) (q : Fin f) (i : Fin 3) :
    vertexPoint N (corner N q i) = face q (StdSimplex.single i) := by
  change (N.vertex.symm (N.vertex _)).val = _
  rw [N.vertex.symm_apply_apply] <;> rfl

def faceEdge (N : Numbering face) (p : Slot f) : Fin N.e :=
  N.edge ⟨openEdge face p, mem_range_self p⟩

def representative (N : Numbering face) (a : Fin N.e) : Slot f :=
  (N.edge.symm a).property.choose

theorem representative_image (N : Numbering face) (a : Fin N.e) :
    openEdge face (representative N a) = (N.edge.symm a).val :=
  (N.edge.symm a).property.choose_spec

def edgeMap (N : Numbering face) (a : Fin N.e) : C(EdgeDomain, Y) :=
  slotMap face (representative N a)

theorem edgeMap_open_image (N : Numbering face) (p : Slot f) :
    edgeMap N (faceEdge N p) '' positiveWeights = openEdge face p := by
  change openEdge face (representative N (N.edge ⟨openEdge face p, mem_range_self p⟩)) = _
  rw [representative_image, N.edge.symm_apply_apply]

def edgeCorner (N : Numbering face) (a : Fin N.e) (i : Fin 2) : Fin N.v :=
  corner N (representative N a).1 (sideCorner (representative N a).2 i)

theorem edgeMap_vertex (N : Numbering face) (a : Fin N.e) (i : Fin 2) :
    edgeMap N a (StdSimplex.single i) = vertexPoint N (edgeCorner N a i) := by
  change slotMap face (representative N a) (StdSimplex.single i) = _
  rw [slotMap_vertex, edgeCorner, corner_point]

def ends (N : Numbering face) (a : Fin N.e) : Sym2 (Fin N.v) :=
  s(edgeCorner N a 0, edgeCorner N a 1)

end Bolza.TorusTwoHoledCutSimplexLabels
