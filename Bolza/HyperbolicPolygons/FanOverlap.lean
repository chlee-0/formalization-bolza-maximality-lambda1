/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.HyperbolicPolygons.FanCoordinates

@[expose] public section
noncomputable section

namespace Bolza.HyperbolicPolygons.FanOverlap
open scoped UpperHalfPlane
open Hexagon Area FanCoordinates MeasureTheory
open ThinPartFanMeasure (spoke spoke_null)
open ThinPartNativeHalfspaces (coordinates coordinates_injective)
open ThinPartFermi (Plane)

theorem x_mem_spoke (x y : ℍ) : x ∈ spoke x y :=
  ⟨0, le_rfl, zero_le_one, by simp⟩

theorem spoke_endpoint_of_zero_score (H : RightAngledHexagon) (i j : Fin 6) (hij : j ≠ i)
    {w : ℍ} (hw : w ∈ H.side i) (hscore : affineScore (H.line j) (coordinates w) = 0) :
    w = H.vertex i ∨ w = H.vertex (i+1) := by
  obtain ⟨t, ht, ht', he⟩ := hw
  rw [score_on_spoke (H.line j) he] at hscore
  have h₁ := vertex_score_nonpos H j i
  have h₂ := vertex_score_nonpos H j (i + 1)
  by_cases he₁ : t = 0
  · exact Or.inl (coordinates_injective (by simpa [he₁] using he))
  by_cases he₂ : t = 1
  · exact Or.inr (coordinates_injective (by simpa [he₂] using he))
  have hpos : 0 < t := lt_of_le_of_ne ht (Ne.symm he₁)
  have hone : 0 < 1-t := sub_pos.mpr (lt_of_le_of_ne ht' he₂)
  exfalso
  by_cases hi : i = j + 1
  · have hj : i + 1 ≠ j := by
      intro hj
      rw [hi, add_assoc] at hj
      have hne : (1 : Fin 6) + 1 ≠ 0 := by decide +kernel
      exact hne (add_left_cancel (hj.trans (add_zero j).symm))
    have hj' : i + 1 ≠ j + 1 := fun h => hij (add_right_cancel h).symm
    have hneg := vertex_score_neg H j (i+1) hj hj'
    exact (add_neg_of_nonpos_of_neg (mul_nonpos_of_nonneg_of_nonpos hone.le h₁)
      (mul_neg_of_pos_of_neg hpos hneg)).ne hscore
  · have hneg := vertex_score_neg H j i hij.symm hi
    exact (add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg hone hneg)
      (mul_nonpos_of_nonneg_of_nonpos ht h₂)).ne hscore

theorem side_in_region (H : RightAngledHexagon) (i : Fin 6) :
    H.side i ⊆ region H := by
  intro z hz
  refine Set.mem_iInter.mpr fun j => ?_
  have hh := spoke_score_nonpos H j (vertex_in_region H i) (vertex_in_region H (i+1)) hz
  rw [score_eq] at hh
  have hpos : 0 < 2 * z.im := mul_pos (by norm_num) z.im_pos
  exact nonpos_of_mul_nonpos_left hh hpos

/-- Compare two ray parameters at the supporting line which is reached
by the first ray. A negative score at the apex fixes the inequality sign. -/
theorem parameter_le (H : RightAngledHexagon) (i : Fin 6) {x y w z : ℍ} {s t : ℝ}
    (hx : affineScore (H.line i) (coordinates x) < 0)
    (hy : y ∈ H.side i) (hw : w ∈ region H) (ht : 0 ≤ t)
    (hs : coordinates z = (1-s) • coordinates x + s • coordinates y)
    (ht' : coordinates z = (1-t) • coordinates x + t • coordinates w) : s ≤ t := by
  have h₁ := score_on_spoke (H.line i) hs
  have h₂ := score_on_spoke (H.line i) ht'
  rw [score_on_side H i hy, mul_zero, add_zero] at h₁
  have hh := mul_nonpos_of_nonneg_of_nonpos ht (region_score_nonpos H hw i)
  by_contra! hst
  have hpos := mul_pos_of_neg_of_neg (sub_neg.mpr hst) hx
  nlinarith only [h₁, h₂, hh, hpos]

theorem eq_of_same_spoke_parameter {x y w z : ℍ} {s : ℝ} (hs : s ≠ 0)
    (hy : coordinates z = (1-s) • coordinates x + s • coordinates y)
    (hw : coordinates z = (1-s) • coordinates x + s • coordinates w) : y = w := by
  have he : s • coordinates y = s • coordinates w := add_left_cancel (hy.symm.trans hw)
  have he' := congrArg (fun v : Plane => s⁻¹ • v) he
  simp only [smul_smul, inv_mul_cancel₀ hs, one_smul] at he'
  exact coordinates_injective he'

theorem fan_inter_subset_spokes (H : RightAngledHexagon) (i j : Fin 4) (hij : i ≠ j) :
    fanTriangle H i ∩ fanTriangle H j ⊆
      spoke (H.vertex 0) (H.vertex (fanIndex i)) ∪
      spoke (H.vertex 0) (H.vertex (fanIndex i + 1)) := by
  rintro z ⟨hi, hj⟩
  by_cases hz : z = H.vertex 0
  · rw [hz]
    exact Or.inl (x_mem_spoke _ _)
  obtain ⟨y, hy, s, hs, hs', he⟩ :=
    (ThinPartFanTriangles.triangle_nested _ _ _ _).mpr hi
  obtain ⟨w, hw, t, ht, ht', hf⟩ :=
    (ThinPartFanTriangles.triangle_nested _ _ _ _).mpr hj
  have hs0 : s ≠ 0 := by
    intro h
    exact hz (coordinates_injective (by simpa [h] using he))
  have hix := vertex_score_neg H (fanIndex i) 0 (by fin_cases i <;> decide +kernel)
    (by fin_cases i <;> decide +kernel)
  have hjx := vertex_score_neg H (fanIndex j) 0 (by fin_cases j <;> decide +kernel)
    (by fin_cases j <;> decide +kernel)
  have hst := parameter_le H (fanIndex i) hix hy (side_in_region H (fanIndex j) hw) ht he hf
  have hts := parameter_le H (fanIndex j) hjx hw (side_in_region H (fanIndex i) hy) hs hf he
  rw [le_antisymm hts hst] at hf
  have hyw := eq_of_same_spoke_parameter hs0 he hf
  have hij' : fanIndex j ≠ fanIndex i := by
    intro h
    change j.castAdd 2 + 1 = i.castAdd 2 + 1 at h
    apply hij
    exact (Fin.castAdd_inj.mp (add_right_cancel h)).symm
  have hscore : affineScore (H.line (fanIndex j)) (coordinates y) = 0 := by
    rw [hyw]
    exact score_on_side H (fanIndex j) hw
  rcases spoke_endpoint_of_zero_score H (fanIndex i) (fanIndex j) hij' hy hscore with hy₁ | hy₂
  · exact Or.inl ⟨s, hs, hs', hy₁ ▸ he⟩
  · exact Or.inr ⟨s, hs, hs', hy₂ ▸ he⟩

/-- Intersections of distinct fan triangles lie on radial spokes of zero
native hyperbolic measure. -/
theorem fan_disjoint_ae (H : RightAngledHexagon) :
    Pairwise (fun i j => AEDisjoint (volume : Measure ℍ) (fanTriangle H i) (fanTriangle H j)) := by
  intro i j hij
  exact measure_mono_null (fan_inter_subset_spokes H i j hij)
    (measure_union_null (spoke_null _ _) (spoke_null _ _))

end Bolza.HyperbolicPolygons.FanOverlap
