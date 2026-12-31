/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsNativeOccurrenceCount
import Bolza.ThinPartTriangleDirections
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsNativeSideSlots

open Set Topology
open CutMeshTriangleBoundary
open CutMeshEqualityPantsNativeRefinement CutMeshEqualityPantsNativeRefinementBoundary
open CutMeshEqualityPantsNativeOccurrenceCount
open ThinPartTriangleDirections ThinPartTriangleSquare
open scoped UpperHalfPlane

/-- Native cyclic side slots retain the order of the characteristic
triangle while their labels identify unordered pairs. -/
def nativeSidePair (T : NativeTriangle) : Fin 3 → Sym2 ℍ :=
  ![s(T.x, T.y), s(T.y, T.z), s(T.z, T.x)]

theorem nativeSidePair_mem (T : NativeTriangle) (i : Fin 3) :
    nativeSidePair T i ∈ triangleEdges T := by
  fin_cases i
  · exact mem_insert _ _
  · exact mem_insert_of_mem _ (mem_insert _ _)
  · exact mem_insert_of_mem _ (mem_insert_of_mem _ (mem_singleton _))

theorem nativeSidePair_exists (T : NativeTriangle) {a : Sym2 ℍ} (ha : a ∈ triangleEdges T) :
    ∃ i, nativeSidePair T i = a := by
  simp only [triangleEdges, mem_insert_iff, mem_singleton_iff] at ha
  rcases ha with h | h | h
  · exact ⟨0, h.symm⟩
  · exact ⟨1, h.symm⟩
  · exact ⟨2, h.symm⟩

private theorem slot_index_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  fin_cases i <;> decide +kernel

theorem nativeSidePair_injective (T : NativeTriangle) (hT : determinant T.x T.y T.z ≠ 0) :
    Function.Injective (nativeSidePair T) := by
  obtain ⟨hxy, hxz, hyz⟩ := determinant_vertices T.x T.y T.z hT
  have h₀₁ : nativeSidePair T 0 ≠ nativeSidePair T 1 := by
    change s(T.x, T.y) ≠ s(T.y, T.z)
    simp [Ne, Sym2.eq_iff, hxy, hxz]
  have h₀₂ : nativeSidePair T 0 ≠ nativeSidePair T 2 := by
    change s(T.x, T.y) ≠ s(T.z, T.x)
    simp [Ne, Sym2.eq_iff, hxz, hyz]
  have h₁₂ : nativeSidePair T 1 ≠ nativeSidePair T 2 := by
    change s(T.y, T.z) ≠ s(T.z, T.x)
    simp [Ne, Sym2.eq_iff, hyz, hxy.symm]
  intro i j h
  rcases slot_index_cases i with rfl | rfl | rfl <;> rcases slot_index_cases j with rfl | rfl | rfl
  all_goals first | rfl | exact (h₀₁ h).elim | exact (h₀₁ h.symm).elim |
    exact (h₀₂ h).elim | exact (h₀₂ h.symm).elim | exact (h₁₂ h).elim | exact (h₁₂ h.symm).elim

abbrev DescendantSideSlots (T : NativeTriangle) (n : ℕ) (e : Sym2 ℍ) :=
  {p : T.descendants n × Fin 3 // nativeSidePair p.1.val p.2 = e}

/-- A native edge has precisely one slot in each incident descendant
triangle. -/
def descendantSideSlotsEquiv (T : NativeTriangle) (n : ℕ)
    (hT : determinant T.x T.y T.z ≠ 0) (e : Sym2 ℍ) :
    DescendantSideSlots T n e ≃ {U : T.descendants n // e ∈ triangleEdges U.val} := by
  let f : DescendantSideSlots T n e → {U : T.descendants n // e ∈ triangleEdges U.val} :=
    fun ⟨p, hp⟩ => ⟨p.1, by
      rw [← hp]
      exact nativeSidePair_mem p.1.val p.2⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · rintro ⟨⟨U, i⟩, hi⟩ ⟨⟨V, j⟩, hj⟩ he
    have hUV : U = V := congrArg Subtype.val he
    subst V
    have hij : i = j :=
      nativeSidePair_injective U.val (NativeTriangle.descendant_det_ne hT U.property) (hi.trans hj.symm)
    exact Subtype.ext (Prod.ext rfl hij)
  · intro U
    obtain ⟨j, hj⟩ := nativeSidePair_exists U.val.val U.property
    exact ⟨⟨(U.val, j), hj⟩, Subtype.ext rfl⟩

open scoped Classical in
theorem descendant_edge_side_slots_card (n : ℕ) {T S : NativeTriangle}
    (hT : determinant T.x T.y T.z ≠ 0) (hS : S ∈ T.descendants n)
    {a b w : ℍ} (he : s(a, b) ∈ triangleEdges S) (hw : w ∈ openSpoke a b) :
    Nat.card (DescendantSideSlots T n s(a, b)) =
      if w ∈ interior T.region then 2 else 1 := by
  exact (Nat.card_congr (descendantSideSlotsEquiv T n hT s(a, b))).trans
    (descendant_edge_triangles_card n hT hS he hw)

end Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsNativeSideSlots
