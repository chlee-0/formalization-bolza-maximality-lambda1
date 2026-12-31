/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutMeshClosedFan
public import Bolza.PaperSkeleton.BersDraft.CutMeshTriangleBoundary
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshFaceSlots

open Set Topology Model Geodesics
open CutMeshFanBases CutMeshFanCoverage CutMeshClosedFan CutMeshPolygonMarks CutMeshTriangleBoundary
open CutTopologyCuffAxes CutTopologyCuffCylinder
open ThinPartNativeHalfspaces ThinPartFanTriangles ThinPartFanMeasure ThinPartTriangleSquare
open scoped UpperHalfPlane

variable {X : Surface} {c : Fin 3 → SimpleGeodesic X}
variable {A : CuffAxes c} {D : CuffCollars c} {x : ℍ}

def faceCorner (P : MarkedPolygonFamily A D x) (q : FanFace P) : Fin 3 → ℍ :=
  ![(P.center q.1).val, baseLeft q.2, baseRight q.2]

/-- Cyclic side slots of the same triangle used in the face cover. -/
def faceSlot (P : MarkedPolygonFamily A D x) (q : FanFace P) (i : Fin 3) : Set ℍ :=
  spoke (faceCorner P q i) (faceCorner P q (i + 1))

def openFaceSlot (P : MarkedPolygonFamily A D x) (q : FanFace P) (i : Fin 3) : Set ℍ :=
  openSpoke (faceCorner P q i) (faceCorner P q (i + 1))

private theorem triangle_vertex_ne {z p q : ℍ} (hd : determinant z p q ≠ 0) :
    z ≠ p ∧ p ≠ q ∧ q ≠ z := by
  refine ⟨fun h => hd ?_, fun h => hd ?_, fun h => hd ?_⟩ <;>
    simp [h, determinant, mul_comm]

theorem faceSlot_endpoint_ne (P : MarkedPolygonFamily A D x) (q : FanFace P) (i : Fin 3) :
    faceCorner P q i ≠ faceCorner P q (i + 1) := by
  have h := triangle_vertex_ne (fanTriangle_determinant_ne P q.1 q.2)
  fin_cases i
  · exact h.1
  · exact h.2.1
  · exact h.2.2

theorem openFaceSlot_eq_sdiff (P : MarkedPolygonFamily A D x) (q : FanFace P) (i : Fin 3) :
    openFaceSlot P q i = faceSlot P q i \ {faceCorner P q i, faceCorner P q (i + 1)} :=
  openSpoke_eq_sdiff (faceSlot_endpoint_ne P q i)

private theorem faceSlot_last (P : MarkedPolygonFamily A D x) (q : FanFace P) :
    faceSlot P q 2 = spoke (P.center q.1).val (baseRight q.2) :=
  spoke_symm (baseRight q.2) (P.center q.1).val

theorem faceBoundary_eq_iUnion_slots (P : MarkedPolygonFamily A D x) (q : FanFace P) :
    faceDomain P q \ interior (faceDomain P q) = ⋃ i, faceSlot P q i := by
  unfold faceDomain
  rw [triangle_sdiff_interior_eq_spokes _ _ _ (fanTriangle_determinant_ne P q.1 q.2)]
  ext u
  constructor
  · rintro (h | h | h)
    · exact mem_iUnion.mpr ⟨0, h⟩
    · exact mem_iUnion.mpr ⟨1, h⟩
    · exact mem_iUnion.mpr ⟨2, (faceSlot_last P q).symm.le h⟩
  · intro hu
    obtain ⟨i, hi⟩ := mem_iUnion.mp hu
    fin_cases i
    · exact Or.inl hi
    · exact Or.inr (Or.inl hi)
    · exact Or.inr (Or.inr ((faceSlot_last P q).le hi))

theorem faceBoundary_eq_vertices_union_openSlots (P : MarkedPolygonFamily A D x) (q : FanFace P) :
    faceDomain P q \ interior (faceDomain P q) =
      range (faceCorner P q) ∪ ⋃ i, openFaceSlot P q i := by
  rw [faceBoundary_eq_iUnion_slots P q]
  ext u
  constructor
  · intro hu
    obtain ⟨i, hi⟩ := mem_iUnion.mp hu
    by_cases h : u ∈ ({faceCorner P q i, faceCorner P q (i + 1)} : Set ℍ)
    · left
      simp only [mem_insert_iff, mem_singleton_iff] at h
      rcases h with h | h
      · exact ⟨i, h.symm⟩
      · exact ⟨i + 1, h.symm⟩
    · right
      exact mem_iUnion.mpr ⟨i, (openFaceSlot_eq_sdiff P q i).symm.le ⟨hi, h⟩⟩
  · rintro (⟨i, rfl⟩ | hu)
    · exact mem_iUnion.mpr ⟨i, (spoke_mem_iff _ _ _).mpr (left_mem_segment ℝ _ _)⟩
    · obtain ⟨i, hi⟩ := mem_iUnion.mp hu
      exact mem_iUnion.mpr ⟨i, ((openFaceSlot_eq_sdiff P q i).le hi).1⟩

end Bolza.PaperSkeleton.BersDraft.CutMeshFaceSlots
