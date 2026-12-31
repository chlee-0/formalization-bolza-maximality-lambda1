/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutMeshTriangleInterior
public import Bolza.TorusSideHandleTriangleSigns
import Bolza.ThinPartSideOrientation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.TorusSideHandleTriangleTransport

open Set Topology PaperSkeleton.Model
open PaperSkeleton.BersDraft.CutMeshTriangleCoordinates
open PaperSkeleton.BersDraft.CutMeshTriangleInterior
open ThinPartFanTriangles ThinPartNativeHalfspaces ThinPartTriangleSquare
open ThinPartSideOrientation ThinPartUniformizingAction TorusSideHandleTriangleSigns
open scoped UpperHalfPlane MatrixGroups

private theorem first_weight (x y z w : ℍ) :
    (faceWeights x y z (coordinates w)).1 = determinant z x w / determinant x y z := by
  simp only [faceWeights, Prod.fst_sub, Prod.snd_sub]
  congr 1
  unfold determinant
  ring

private theorem remaining_weight (x y z w : ℍ) (hd : determinant x y z ≠ 0) :
    1 - (faceWeights x y z (coordinates w)).1 - (faceWeights x y z (coordinates w)).2 =
      determinant y z w / determinant x y z := by
  simp only [faceWeights, Prod.fst_sub, Prod.snd_sub]
  field_simp [hd]
  unfold determinant
  ring

/-- The three strict barycentric inequalities are the determinant
tests for the three consecutive edges. -/
theorem mem_interior_iff_det_ratios {x y z w : ℍ} (hd : determinant x y z ≠ 0) :
    w ∈ interior (triangle x y z) ↔
      0 < determinant x y w / determinant x y z ∧
      0 < determinant y z w / determinant x y z ∧
      0 < determinant z x w / determinant x y z := by
  have h₁ := first_weight x y z w
  have h₂ : (faceWeights x y z (coordinates w)).2 = determinant x y w / determinant x y z := rfl
  have h₀ := remaining_weight x y z w hd
  rw [← h₁, ← h₂, ← h₀]
  have hweights : w ∈ interior (triangle x y z) ↔
      0 < (faceWeights x y z (coordinates w)).1 ∧ 0 < (faceWeights x y z (coordinates w)).2 ∧
      (faceWeights x y z (coordinates w)).1 + (faceWeights x y z (coordinates w)).2 < 1 :=
    mem_triangle_interior_iff_weights x y z hd w
  rw [hweights]
  constructor
  · rintro ⟨hfirst, hsecond, hsum⟩
    exact ⟨hsecond, by linarith only [hsum], hfirst⟩
  · rintro ⟨hsecond, hlast, hfirst⟩
    exact ⟨hfirst, hsecond, by linarith only [hlast]⟩

private theorem div_div_pos_iff {r s P Q : ℝ} (hs : s ≠ 0) (hP : 0 < P) (hQ : 0 < Q) :
    0 < (r / P) / (s / Q) ↔ 0 < r / s := by
  have he : (r / P) / (s / Q) = (r / s) * (Q / P) := by
    field_simp [hs, hP.ne', hQ.ne'] <;> ring
  rw [he]
  exact mul_pos_iff_of_pos_right (div_pos hQ hP)

private theorem native_ratio_pos_iff (a : SL(2, ℝ)) (u v w x y z : ℍ)
    (hd : determinant x y z ≠ 0) :
    0 < determinant (nativeSL2 a u) (nativeSL2 a v) (nativeSL2 a w) /
        determinant (nativeSL2 a x) (nativeSL2 a y) (nativeSL2 a z) ↔
      0 < determinant u v w / determinant x y z := by
  rw [native_determinant a u v w, native_determinant a x y z]
  exact div_div_pos_iff hd
    (mul_pos (mul_pos (matrixWeight_pos a u) (matrixWeight_pos a v)) (matrixWeight_pos a w))
    (mul_pos (mul_pos (matrixWeight_pos a x) (matrixWeight_pos a y)) (matrixWeight_pos a z))

/-- Deck motion takes the interior of the literal geodesic triangle to
the interior defined by the same three transported vertices. -/
theorem mem_interior_deck_triangle_iff (X : Surface) (g : X.group) {x y z w : ℍ}
    (hd : determinant x y z ≠ 0) :
    (g : ℍ ≃ᵢ ℍ) w ∈ interior (triangle ((g : ℍ ≃ᵢ ℍ) x) ((g : ℍ ≃ᵢ ℍ) y) ((g : ℍ ≃ᵢ ℍ) z)) ↔
      w ∈ interior (triangle x y z) := by
  rw [mem_interior_iff_det_ratios (determinant_deck_ne X g hd), mem_interior_iff_det_ratios hd]
  obtain ⟨a, ha⟩ := X.orientation g
  rw [← ha]
  simp only [native_ratio_pos_iff a x y w x y z hd, native_ratio_pos_iff a y z w x y z hd,
    native_ratio_pos_iff a z x w x y z hd]

end Bolza.TorusSideHandleTriangleTransport
