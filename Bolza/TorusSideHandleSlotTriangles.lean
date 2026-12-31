/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.TorusSideHandlePatchDisjoint
public import Bolza.TorusSideHandlePairedDevelopment
import all Bolza.TorusSideHandleSlotDevelopment
import Bolza.ThinPartJunctionCorners
import Bolza.ThinPartTriangleAngles
import Mathlib.Tactic.FinCases

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.TorusSideHandleSlotTriangles

open Set Topology PaperSkeleton.Model
open PaperSkeleton.BersDraft.CutMeshCellRealization
open PaperSkeleton.BersDraft.CutTopologyTriangleProjection
open ThinPartFanTriangles ThinPartTriangleSquare
open ThinPartJunctionCorners (triangle_cyclic)
open ThinPartTriangleAngles (triangle_swap)
open ThinPartTriangleDirections (determinant_vertices)
open TorusSideHandleFaceRamps TorusSideHandleSlotDevelopment TorusSideHandlePatchDisjoint
open TorusSideHandleTriangleTransport
open scoped UpperHalfPlane

variable {X : Surface} {E : EdgeDomain ≃ₜ EdgeDomain} {V : Fin 3 → ℍ} {i : Fin 3} {x y : ℍ}

private theorem endpoints_order (P : SlotDevelopment X E V i x y) :
    ((P.motion : ℍ ≃ᵢ ℍ) (V i) = x ∧ (P.motion : ℍ ≃ᵢ ℍ) (V (i + 1)) = y) ∨
      ((P.motion : ℍ ≃ᵢ ℍ) (V i) = y ∧ (P.motion : ℍ ≃ᵢ ℍ) (V (i + 1)) = x) := by
  have hleft := P.endpoints 0
  have hright := P.endpoints 1
  have hne := endpoint_numbers_ne E
  rcases endpoint_number_cases E 0 with h₀ | h₀ <;> rcases endpoint_number_cases E 1 with h₁ | h₁
  · exact (hne (h₀.trans h₁.symm)).elim
  · exact Or.inl ⟨by simpa [h₀, sideCorner] using hleft, by simpa [h₁, sideCorner] using hright⟩
  · exact Or.inr ⟨by simpa [h₀, sideCorner] using hleft, by simpa [h₁, sideCorner] using hright⟩
  · exact (hne (h₀.trans h₁.symm)).elim

private theorem triangle_cyclic_index (W : Fin 3 → ℍ) (i : Fin 3) :
    triangle (W i) (W (i + 1)) (W (i + 2)) = triangle (W 0) (W 1) (W 2) := by
  fin_cases i
  · rfl
  · exact (triangle_cyclic (W 0) (W 1) (W 2)).symm
  · exact ((triangle_cyclic (W 0) (W 1) (W 2)).trans (triangle_cyclic (W 1) (W 2) (W 0))).symm

private theorem triangle_common_edge (P : SlotDevelopment X E V i x y) :
    triangle x y P.apex =
      triangle ((P.motion : ℍ ≃ᵢ ℍ) (V 0)) ((P.motion : ℍ ≃ᵢ ℍ) (V 1)) ((P.motion : ℍ ≃ᵢ ℍ) (V 2)) := by
  have he := triangle_cyclic_index (fun j => (P.motion : ℍ ≃ᵢ ℍ) (V j)) i
  change triangle ((P.motion : ℍ ≃ᵢ ℍ) (V i)) ((P.motion : ℍ ≃ᵢ ℍ) (V (i + 1))) P.apex = _ at he
  rcases endpoints_order P with ⟨h₀, h₁⟩ | ⟨h₀, h₁⟩
  · rw [h₀, h₁] at he
    exact he
  · rw [h₀, h₁] at he
    rw [triangle_cyclic y x P.apex, triangle_swap x P.apex y] at he
    exact he

/-- Reading a translated patch from the common side preserves its open
triangle, regardless of the direction of that attaching map. -/
theorem slot_interior_eq_developed (P : SlotDevelopment X E V i x y) (T : TrianglePatch X)
    (hV : determinant (V 0) (V 1) (V 2) ≠ 0)
    (htriangle : triangle (V 0) (V 1) (V 2) = triangle T.x T.p T.q) :
    interior (triangle x y P.apex) = developedInterior T P.motion := by
  rw [triangle_common_edge P]
  ext z
  have ht := mem_interior_deck_triangle_iff X P.motion
    (w := (P.motion : ℍ ≃ᵢ ℍ).symm z) hV
  rw [IsometryEquiv.apply_symm_apply, htriangle] at ht
  exact ht.trans (mem_developedInterior_iff T P.motion z).symm

private theorem endpoint_set (P : SlotDevelopment X E V i x y) :
    ({(P.motion : ℍ ≃ᵢ ℍ) (V i), (P.motion : ℍ ≃ᵢ ℍ) (V (i + 1))} : Set ℍ) = {x, y} := by
  rcases endpoints_order P with ⟨h₀, h₁⟩ | ⟨h₀, h₁⟩
  · rw [h₀, h₁]
  · rw [h₀, h₁, pair_comm]

private theorem vertex_injective (hV : determinant (V 0) (V 1) (V 2) ≠ 0) : Function.Injective V := by
  obtain ⟨h₀₁, h₀₂, h₁₂⟩ := determinant_vertices (V 0) (V 1) (V 2) hV
  intro k l he
  fin_cases k <;> fin_cases l <;> first
    | rfl
    | exact (h₀₁ he).elim
    | exact (h₀₂ he).elim
    | exact (h₀₁ he.symm).elim
    | exact (h₁₂ he).elim
    | exact (h₀₂ he.symm).elim
    | exact (h₁₂ he.symm).elim

/-- Two distinct slots of one nondegenerate face that develop onto the
same edge use different deck motions. -/
theorem slot_motions_ne {F : EdgeDomain ≃ₜ EdgeDomain} {j : Fin 3}
    (P : SlotDevelopment X E V i x y) (Q : SlotDevelopment X F V j x y)
    (hV : determinant (V 0) (V 1) (V 2) ≠ 0) (hij : i ≠ j) : P.motion ≠ Q.motion := by
  intro he
  let A : Fin 3 → ℍ := fun k => (P.motion : ℍ ≃ᵢ ℍ) (V k)
  have hA : Function.Injective A := (P.motion : ℍ ≃ᵢ ℍ).injective.comp (vertex_injective hV)
  have hset := (endpoint_set P).trans (endpoint_set Q).symm
  rw [← he] at hset
  change ({A i, A (i + 1)} : Set ℍ) = {A j, A (j + 1)} at hset
  have hi₀ : A i ∈ ({A i, A (i + 1)} : Set ℍ) := by simp
  have hi₁ : A (i + 1) ∈ ({A i, A (i + 1)} : Set ℍ) := by simp
  have h₀ : A i ∈ ({A j, A (j + 1)} : Set ℍ) := hset ▸ hi₀
  have h₁ : A (i + 1) ∈ ({A j, A (j + 1)} : Set ℍ) := hset ▸ hi₁
  simp only [mem_insert_iff, mem_singleton_iff] at h₀ h₁
  rcases h₀ with h₀ | h₀
  · exact hij (hA h₀)
  · rcases h₁ with h₁ | h₁
    · have hstep : ∀ k : Fin 3, k + 1 + 1 ≠ k := by decide +kernel
      exact hstep j ((hA h₀) ▸ (hA h₁))
    · exact hij (add_right_cancel (hA h₁))

end Bolza.TorusSideHandleSlotTriangles
