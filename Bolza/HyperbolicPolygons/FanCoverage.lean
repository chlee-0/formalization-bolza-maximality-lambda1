/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.HyperbolicPolygons.FanCoordinates

@[expose] public section
noncomputable section

namespace Bolza.HyperbolicPolygons.FanCoverage
open scoped UpperHalfPlane
open Hexagon Area FanCoordinates
open ThinPartNativeHalfspaces (coordinates)
open ThinPartTriangleSquare (determinant)
open ThinPartTriangleDirections (determinant_cyclic)
open ThinPartTriangleAngles (determinant_swap)

def orientation (H : RightAngledHexagon) : ℝ :=
  determinant (H.vertex 0) (H.vertex 1) (H.vertex 2)

def consecutiveDet (H : RightAngledHexagon) (i : Fin 6) : ℝ :=
  determinant (H.vertex i) (H.vertex (i + 1)) (H.vertex (i + 1 + 1))

theorem orientation_pos_zero (H : RightAngledHexagon) :
    0 < orientation H * consecutiveDet H 0 := by
  have h : orientation H ≠ 0 := fan_determinant_ne H 0
  change 0 < orientation H * orientation H
  exact mul_self_pos.mpr h

theorem orientation_step (H : RightAngledHexagon) (i : Fin 6)
    (h : 0 < orientation H * consecutiveDet H i) :
    0 < orientation H * consecutiveDet H (i + 1) := by
  have h₁ : (0 : Fin 6) ≠ 1 := by decide +kernel
  have h₂ : (0 : Fin 6) ≠ 1 + 1 := by decide +kernel
  have h₃ (j : Fin 6) : j + 1 ≠ j := by
    intro he
    exact h₁ (add_left_cancel ((add_zero j).trans he.symm))
  have hi : i ≠ i + 1 + 1 := by
    intro he
    exact h₂ (add_left_cancel ((add_zero i).trans (he.trans (add_assoc i 1 1))))
  have hj : i + 1 + 1 + 1 ≠ i + 1 := by
    intro he
    apply h₂
    exact add_left_cancel ((add_zero (i + 1)).trans (he.symm.trans (add_assoc (i + 1) 1 1)))
  have h₀ : 0 < orientation H * determinant
      (H.vertex (i + 1)) (H.vertex (i + 1 + 1)) (H.vertex i) := by
    rw [determinant_cyclic]
    exact h
  exact oriented_det_pos (H.line (i + 1)) (orientation H)
    (H.start_mem (i + 1)) (H.end_mem (i + 1))
    (vertex_score_neg H (i + 1) i (Ne.symm (h₃ i)) hi)
    (vertex_score_neg H (i + 1) (i + 1 + 1 + 1) hj (h₃ (i + 1 + 1)))
    h₀

theorem orientation_consecutive (H : RightAngledHexagon) (i : Fin 6) :
    0 < orientation H * consecutiveDet H i := by
  have h₀ := orientation_pos_zero H
  have h₁ := orientation_step H 0 h₀
  have h₂ := orientation_step H 1 h₁
  have h₃ := orientation_step H 2 h₂
  have h₄ := orientation_step H 3 h₃
  have h₅ := orientation_step H 4 h₄
  fin_cases i
  · exact h₀
  · exact h₁
  · exact h₂
  · exact h₃
  · exact h₄
  · exact h₅

theorem orientation_fan (H : RightAngledHexagon) (i : Fin 4) :
    0 < orientation H * determinant (H.vertex 0)
      (H.vertex (fanIndex i)) (H.vertex (fanIndex i + 1)) := by
  let j := fanIndex i
  have h₀ : (0 : Fin 6) ≠ j := by fin_cases i <;> decide +kernel
  have h₀' : (0 : Fin 6) ≠ j + 1 := by fin_cases i <;> decide +kernel
  have hj : j + 1 + 1 ≠ j := by fin_cases i <;> decide +kernel
  have hj' : j + 1 + 1 ≠ j + 1 := by fin_cases i <;> decide +kernel
  rw [← determinant_cyclic (H.vertex 0)]
  exact oriented_det_pos (H.line j) (orientation H) (H.start_mem j) (H.end_mem j)
    (vertex_score_neg H j (j + 1 + 1) hj hj')
    (vertex_score_neg H j 0 h₀ h₀') (orientation_consecutive H j)

theorem orientation_last_ray (H : RightAngledHexagon) :
    0 < orientation H * determinant (H.vertex 0) (H.vertex 1) (H.vertex 5) := by
  exact oriented_det_pos (H.line 0) (orientation H) (H.start_mem 0) (H.end_mem 0)
    (vertex_score_neg H 0 2 (by decide +kernel) (by decide +kernel))
    (vertex_score_neg H 0 5 (by decide +kernel) (by decide +kernel)) (orientation_pos_zero H)

theorem first_ray_nonneg (H : RightAngledHexagon) {z : ℍ} (hz : z ∈ region H) :
    0 ≤ orientation H * determinant (H.vertex 0) (H.vertex 1) z :=
  oriented_det_nonneg (H.line 0) (orientation H) (H.start_mem 0) (H.end_mem 0)
    (vertex_score_neg H 0 2 (by decide +kernel) (by decide +kernel))
    (region_score_nonpos H hz 0) (orientation_pos_zero H)

theorem last_ray_nonpos (H : RightAngledHexagon) {z : ℍ} (hz : z ∈ region H) :
    orientation H * determinant (H.vertex 0) (H.vertex 5) z ≤ 0 := by
  have h : 0 < orientation H * determinant (H.vertex 5) (H.vertex 0) (H.vertex 1) := by
    rw [← determinant_cyclic (H.vertex 5) (H.vertex 0) (H.vertex 1)]
    exact orientation_last_ray H
  have hp := oriented_det_nonneg (H.line 5) (orientation H) (H.start_mem 5) (H.end_mem 5)
    (vertex_score_neg H 5 1 (by decide +kernel) (by decide +kernel))
    (region_score_nonpos H hz 5) h
  change 0 ≤ orientation H * determinant (H.vertex 5) (H.vertex 0) z at hp
  rw [← determinant_cyclic (H.vertex 5) (H.vertex 0) z, determinant_swap, mul_neg] at hp
  exact neg_nonneg.mp hp

/-- The signed determinants against the first and last ray bracket zero.
The finite chain of four intervals therefore supplies a bracketing edge. -/
theorem ray_bracket (H : RightAngledHexagon) {z : ℍ} (hz : z ∈ region H) :
    ∃ i : Fin 4, 0 ≤ orientation H * determinant (H.vertex 0) (H.vertex (fanIndex i)) z ∧
      orientation H * determinant (H.vertex 0) (H.vertex (fanIndex i + 1)) z ≤ 0 := by
  by_cases h₂ : orientation H * determinant (H.vertex 0) (H.vertex 2) z ≤ 0
  · exact ⟨0, first_ray_nonneg H hz, h₂⟩
  by_cases h₃ : orientation H * determinant (H.vertex 0) (H.vertex 3) z ≤ 0
  · exact ⟨1, (lt_of_not_ge h₂).le, h₃⟩
  by_cases h₄ : orientation H * determinant (H.vertex 0) (H.vertex 4) z ≤ 0
  · exact ⟨2, (lt_of_not_ge h₃).le, h₄⟩
  · exact ⟨3, (lt_of_not_ge h₄).le, last_ray_nonpos H hz⟩

theorem div_nonneg_of_orientation {e a b : ℝ} (ha : 0 ≤ e * a) (hb : 0 < e * b) :
    0 ≤ a / b := by
  have he : e ≠ 0 := (mul_ne_zero_iff.mp (ne_of_gt hb)).1
  have hb' : b ≠ 0 := (mul_ne_zero_iff.mp (ne_of_gt hb)).2
  calc
    0 ≤ (e * a) / (e * b) := div_nonneg ha hb.le
    _ = a / b := by field_simp [he, hb'] <;> ring

/-- Barycentric coordinates by the two determinants with base vertex `x`. -/
theorem barycentric_det (x p q z : ℍ) (hd : determinant x p q ≠ 0) :
    let u := determinant x z q / determinant x p q
    let v := determinant x p z / determinant x p q
    coordinates z = (1-u-v) • coordinates x + u • coordinates p + v • coordinates q := by
  dsimp only
  apply Prod.ext <;>
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
    field_simp [hd] <;> unfold determinant <;> ring

theorem triangle_of_bracket (H : RightAngledHexagon) {z : ℍ} (hz : z ∈ region H) (i : Fin 4)
    (h₁ : 0 ≤ orientation H * determinant (H.vertex 0) (H.vertex (fanIndex i)) z)
    (h₂ : orientation H * determinant (H.vertex 0) (H.vertex (fanIndex i + 1)) z ≤ 0) :
    z ∈ fanTriangle H i := by
  let x := H.vertex 0
  let p := H.vertex (fanIndex i)
  let q := H.vertex (fanIndex i + 1)
  let u := determinant x z q / determinant x p q
  let v := determinant x p z / determinant x p q
  have hd : 0 < orientation H * determinant x p q := orientation_fan H i
  have h₂' : 0 ≤ orientation H * determinant x z q := by
    change orientation H * determinant x q z ≤ 0 at h₂
    rw [determinant_swap, mul_neg]
    exact neg_nonneg.mpr h₂
  have hu : 0 ≤ u := div_nonneg_of_orientation h₂' hd
  have hv : 0 ≤ v := div_nonneg_of_orientation h₁ hd
  have he : coordinates z = (1-u-v) • coordinates x + u • coordinates p + v • coordinates q :=
    barycentric_det x p q z (fan_determinant_ne H i)
  have hs := region_score_nonpos H hz (fanIndex i)
  rw [he, score_affine_three] at hs
  have hp : affineScore (H.line (fanIndex i)) (coordinates p) = 0 :=
    score_eq_zero _ (H.start_mem (fanIndex i))
  have hq : affineScore (H.line (fanIndex i)) (coordinates q) = 0 :=
    score_eq_zero _ (H.end_mem (fanIndex i))
  simp only [hp, hq, mul_zero, add_zero] at hs
  have hx : affineScore (H.line (fanIndex i)) (coordinates x) < 0 :=
    vertex_score_neg H (fanIndex i) 0 (by fin_cases i <;> decide +kernel)
      (by fin_cases i <;> decide +kernel)
  have huv : u + v ≤ 1 := by
    by_contra! hh
    have hh' : 1-u-v < 0 := by linarith
    exact (not_lt_of_ge hs) (mul_pos_of_neg_of_neg hh' hx)
  exact ⟨u,v,hu,hv,huv,he⟩

/-- The four closed triangles cover the original half-plane intersection. -/
theorem fan_cover (H : RightAngledHexagon) :
    region H = ⋃ i, fanTriangle H i := by
  apply Set.Subset.antisymm
  · intro z hz
    obtain ⟨i, hp, hq⟩ := ray_bracket H hz
    exact Set.mem_iUnion.mpr ⟨i, triangle_of_bracket H hz i hp hq⟩
  · intro z hz
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hz
    exact fan_subset_region H i hi

end Bolza.HyperbolicPolygons.FanCoverage
