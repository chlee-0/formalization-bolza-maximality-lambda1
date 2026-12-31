/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutMeshExistBaseVertices
public import Bolza.PaperSkeleton.BersDraft.CutMeshExistRadialVertices
public import Bolza.PaperSkeleton.BersDraft.CutMeshExistSlotClosure
import Bolza.PaperSkeleton.BersDraft.CutMeshGlobalBaseIncidence

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshExistEndpoints

open Set Topology Model Geodesics
open CutMeshClosedFan CutMeshExistBaseVertices CutMeshExistCorners CutMeshExistRadialVertices
open CutMeshExistSlotClosure CutMeshGlobalBaseIncidence CutMeshPolygonMarks CutMeshRadialSlotImages
open CutTopologyCuffAxes CutTopologyCuffCylinder
open scoped UpperHalfPlane

variable {X : Surface} {c : Fin 3 → SimpleGeodesic X}
variable {A : CuffAxes c} {D : CuffCollars c} {x : ℍ}

theorem cornerImage_not_mem_openSlot (P : MarkedPolygonFamily A D x)
    (q r : FanFace P) (i j : Fin 3) : cornerImage P r j ∉ openSlotImage P q i := by
  by_cases hi : i = 1
  · subst i
    exact cornerImage_not_mem_openBase P q r j
  · exact cornerImage_not_mem_openRadial P q r i j hi

/-- A common point identifies an open edge in the cut. Its two
representing slots may have different orientations. -/
theorem openSlotImage_eq_of_contact (P : MarkedPolygonFamily A D x)
    {q r : FanFace P} {i j : Fin 3} (h : (openSlotImage P q i ∩ openSlotImage P r j).Nonempty) :
    openSlotImage P q i = openSlotImage P r j := by
  by_cases hi : i = 1
  · subst i
    by_cases hj : j = 1
    · subst j
      exact baseSlotImage_eq_of_contact P h
    · obtain ⟨y, hq, hr⟩ := h
      exact (Set.disjoint_left.mp (radialSlotImage_disjoint_base P hj) hr hq).elim
  · by_cases hj : j = 1
    · subst j
      obtain ⟨y, hq, hr⟩ := h
      exact (Set.disjoint_left.mp (radialSlotImage_disjoint_base P hi) hq hr).elim
    · exact radialSlotImage_eq_of_contact P hi hj h

private theorem slotEndpointSet_eq_closure_sdiff (P : MarkedPolygonFamily A D x)
    (q : FanFace P) (i : Fin 3) :
    ({cornerImage P q i, cornerImage P q (i + 1)} : Set X.carrier) =
      closure (openSlotImage P q i) \ openSlotImage P q i := by
  rw [closure_openSlotImage P q i, closedSlotImage_eq_union P q i]
  ext y
  constructor
  · intro hy
    refine ⟨Or.inr hy, ?_⟩
    simp only [mem_insert_iff, mem_singleton_iff] at hy
    rcases hy with rfl | rfl
    · exact cornerImage_not_mem_openSlot P q q i i
    · exact cornerImage_not_mem_openSlot P q q i (i + 1)
  · rintro ⟨hy | hy, hn⟩
    · exact (hn hy).elim
    · exact hy

/-- The unordered pair of corner images descends to the open-edge
classes on the actual compact cut. -/
theorem slotEnds_eq_of_contact (P : MarkedPolygonFamily A D x)
    {q r : FanFace P} {i j : Fin 3} (h : (openSlotImage P q i ∩ openSlotImage P r j).Nonempty) :
    s(cornerImage P q i, cornerImage P q (i + 1)) =
      s(cornerImage P r j, cornerImage P r (j + 1)) := by
  apply Sym2.eq_iff.mpr
  apply Set.pair_eq_pair_iff.mp
  rw [slotEndpointSet_eq_closure_sdiff P q i, slotEndpointSet_eq_closure_sdiff P r j,
    openSlotImage_eq_of_contact P h]

end Bolza.PaperSkeleton.BersDraft.CutMeshExistEndpoints
