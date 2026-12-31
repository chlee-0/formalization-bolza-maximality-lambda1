/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutMeshCellRealization
import Mathlib.SetTheory.Cardinal.Finite

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.TorusSideHandleClosedLabels

open Set Topology Convexity
open PaperSkeleton.BersDraft.CutMeshCellRealization

variable {Y : Type} [TopologicalSpace Y] {f : ℕ}

/-- Restrict an actual closed face to its indicated side. -/
def slotMap (G : Fin f → C(FaceDomain, Y)) (s : Fin f × Fin 3) : C(EdgeDomain, Y) :=
  ⟨fun t => G s.1 (StdSimplex.map (sideCorner s.2) t),
    (G s.1).continuous.comp (StdSimplex.continuous_map (R := ℝ) (sideCorner s.2))⟩

def cornerPoint (G : Fin f → C(FaceDomain, Y)) (s : Fin f × Fin 3) : Y :=
  G s.1 (StdSimplex.single s.2)

def openSlot (G : Fin f → C(FaceDomain, Y)) (s : Fin f × Fin 3) : Set Y :=
  slotMap G s '' positiveWeights

abbrev VertexLabel (G : Fin f → C(FaceDomain, Y)) := range (cornerPoint G)

abbrev EdgeLabel (G : Fin f → C(FaceDomain, Y)) := range (openSlot G)

def vertexNumber (G : Fin f → C(FaceDomain, Y)) : VertexLabel G ≃ Fin (Nat.card (VertexLabel G)) := by
  letI vertexLabelsFinite : Finite (VertexLabel G) := (finite_range (cornerPoint G)).to_subtype
  exact Finite.equivFin _

def edgeNumber (G : Fin f → C(FaceDomain, Y)) : EdgeLabel G ≃ Fin (Nat.card (EdgeLabel G)) := by
  letI edgeLabelsFinite : Finite (EdgeLabel G) := (finite_range (openSlot G)).to_subtype
  exact Finite.equivFin _

def vertexPoint (G : Fin f → C(FaceDomain, Y)) (a : Fin (Nat.card (VertexLabel G))) : Y :=
  ((vertexNumber G).symm a).val

def corner (G : Fin f → C(FaceDomain, Y)) (q : Fin f) (i : Fin 3) : Fin (Nat.card (VertexLabel G)) :=
  vertexNumber G ⟨cornerPoint G (q, i), mem_range_self (q, i)⟩

def faceEdge (G : Fin f → C(FaceDomain, Y)) (q : Fin f) (i : Fin 3) : Fin (Nat.card (EdgeLabel G)) :=
  edgeNumber G ⟨openSlot G (q, i), mem_range_self (q, i)⟩

theorem vertexPoint_corner (G : Fin f → C(FaceDomain, Y)) (q : Fin f) (i : Fin 3) :
    vertexPoint G (corner G q i) = G q (StdSimplex.single i) := by
  simp only [vertexPoint, corner, Equiv.symm_apply_apply, cornerPoint]

theorem vertexPoint_injective (G : Fin f → C(FaceDomain, Y)) : Function.Injective (vertexPoint G) :=
  fun _ _ h => (vertexNumber G).symm.injective (Subtype.ext h)

theorem corner_eq_iff (G : Fin f → C(FaceDomain, Y)) (q r : Fin f) (i j : Fin 3) :
    corner G q i = corner G r j ↔ G q (StdSimplex.single i) = G r (StdSimplex.single j) := by
  rw [← vertexPoint_corner G q i, ← vertexPoint_corner G r j]
  exact ⟨congrArg (vertexPoint G), fun h => vertexPoint_injective G h⟩

theorem faceEdge_eq_iff (G : Fin f → C(FaceDomain, Y)) (q r : Fin f) (i j : Fin 3) :
    faceEdge G q i = faceEdge G r j ↔ openSlot G (q, i) = openSlot G (r, j) := by
  exact ⟨fun h => congrArg (fun e : EdgeLabel G => e.val) ((edgeNumber G).injective h),
    fun h => congrArg (edgeNumber G) (Subtype.ext h)⟩

def edgeRepresentative (G : Fin f → C(FaceDomain, Y)) (a : Fin (Nat.card (EdgeLabel G))) : Fin f × Fin 3 :=
  ((edgeNumber G).symm a).property.choose

theorem openSlot_edgeRepresentative (G : Fin f → C(FaceDomain, Y)) (a : Fin (Nat.card (EdgeLabel G))) :
    openSlot G (edgeRepresentative G a) = ((edgeNumber G).symm a).val :=
  ((edgeNumber G).symm a).property.choose_spec

theorem openSlot_faceEdge (G : Fin f → C(FaceDomain, Y)) (q : Fin f) (i : Fin 3) :
    openSlot G (edgeRepresentative G (faceEdge G q i)) = openSlot G (q, i) := by
  rw [openSlot_edgeRepresentative, faceEdge, Equiv.symm_apply_apply]

end Bolza.TorusSideHandleClosedLabels
