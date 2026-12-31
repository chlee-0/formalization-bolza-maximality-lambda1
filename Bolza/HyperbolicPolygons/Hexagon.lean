/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.HyperbolicPolygons.Lines
public import Bolza.ThinPartFanTriangles

@[expose] public section
noncomputable section

namespace Bolza.HyperbolicPolygons.Hexagon
open scoped UpperHalfPlane
open Coordinates Lines Real

open ThinPartNativeHalfspaces (coordinates)

def affineScore (L : GeodesicLine) (p : ThinPartFermi.Plane) : ℝ :=
  2 * L.outward.1 * p.1 + (L.outward.2.1 - L.outward.2.2) * p.2 -
    (L.outward.2.1 + L.outward.2.2)

theorem score_eq (L : GeodesicLine) (z : ℍ) :
    affineScore L (coordinates z) = form (coord z) L.outward * (2 * z.im) :=
  (form_coord_affine L.outward z).symm

theorem score_affine_three (L : GeodesicLine) (x p q : ThinPartFermi.Plane) (u v : ℝ) :
    affineScore L ((1-u-v) • x + u • p + v • q) =
      (1-u-v) * affineScore L x + u * affineScore L p + v * affineScore L q := by
  simp only [affineScore, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

theorem score_affine_two (L : GeodesicLine) (p q : ThinPartFermi.Plane) (u : ℝ) :
    affineScore L ((1-u) • p + u • q) = (1-u) * affineScore L p + u * affineScore L q := by
  simp only [affineScore, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

/-- A convex right-angled geodesic hexagon. Side `i` runs from vertex `i` to
vertex `i+1`; its outward normal puts all four other vertices strictly inside
the corresponding half-plane. The labelling can run in either orientation. -/
structure RightAngledHexagon where
  vertex : Fin 6 → ℍ
  line : Fin 6 → GeodesicLine
  start_mem : ∀ i : Fin 6, vertex i ∈ (line i).carrier
  end_mem : ∀ i : Fin 6, vertex (i + 1) ∈ (line i).carrier
  right_angle : ∀ i : Fin 6, (line i).Perpendicular (line (i + 1))
  strict_side : ∀ i j : Fin 6, j ≠ i → j ≠ i + 1 →
    form (coord (vertex j)) (line i).outward < 0

def RightAngledHexagon.side (H : RightAngledHexagon) (i : Fin 6) : Set ℍ :=
  ThinPartFanMeasure.spoke (H.vertex i) (H.vertex (i + 1))

theorem RightAngledHexagon.side_subset_line (H : RightAngledHexagon) (i : Fin 6) :
    H.side i ⊆ (H.line i).carrier := by
  rintro z ⟨t, -, -, ht⟩
  have hp : form (coord (H.vertex i)) (H.line i).outward = 0 := H.start_mem i
  have hq : form (coord (H.vertex (i + 1))) (H.line i).outward = 0 := H.end_mem i
  have h := score_eq (H.line i) z
  rw [ht, score_affine_two] at h
  simp only [score_eq, hp, hq, zero_mul, mul_zero, zero_add] at h
  exact (mul_eq_zero.mp h.symm).resolve_right (mul_ne_zero two_ne_zero z.im_ne_zero)

theorem RightAngledHexagon.vertex_in_halfPlane (H : RightAngledHexagon) (i j : Fin 6) :
    H.vertex j ∈ (H.line i).halfPlane := by
  by_cases hi : j = i
  · subst j
    exact le_of_eq (H.start_mem i)
  by_cases hj : j = i + 1
  · subst j
    exact le_of_eq (H.end_mem i)
  exact (H.strict_side i j hi hj).le

def RightAngledHexagon.length (H : RightAngledHexagon) (i : Fin 6) : ℝ :=
  dist (H.vertex i) (H.vertex (i + 1))

theorem RightAngledHexagon.injective_vertex (H : RightAngledHexagon) :
    Function.Injective H.vertex := by
  intro i j h
  by_contra hij
  by_cases hj : j = i + 1
  · subst j
    have hi : i ≠ i + 1 + 1 := by
      intro he
      have hn : (0 : Fin 6) ≠ 1 + 1 := by decide +kernel
      exact hn (add_left_cancel ((add_zero i).trans (he.trans (add_assoc _ _ _))))
    have hs := H.strict_side (i + 1) i hij hi
    have hz : form (coord (H.vertex (i + 1))) (H.line (i + 1)).outward = 0 :=
      H.start_mem (i + 1)
    rw [h, hz] at hs
    exact (lt_irrefl 0) hs
  · have hs := H.strict_side i j (Ne.symm hij) hj
    have hz : form (coord (H.vertex i)) (H.line i).outward = 0 := H.start_mem i
    rw [← h, hz] at hs
    exact (lt_irrefl 0) hs

theorem RightAngledHexagon.length_pos (H : RightAngledHexagon) (i : Fin 6) :
    0 < H.length i := by
  apply dist_pos.mpr
  intro h
  have h' := H.injective_vertex h
  have he : (1 : Fin 6) ≠ 0 := by decide +kernel
  exact he (add_left_cancel (h'.symm.trans (add_zero i).symm))

/-- The two outward normals on the ends of any side give the matrix entry
`-cosh(length)` and its two companion endpoint expressions. -/
theorem RightAngledHexagon.side_boost (H : RightAngledHexagon) (i : Fin 6) :
    form (H.line i).outward (H.line (i + 2)).outward = -cosh (H.length (i + 1)) ∧
      (H.line i).outward = sinh (H.length (i + 1)) • coord (H.vertex (i + 2)) -
        cosh (H.length (i + 1)) • (H.line (i + 2)).outward ∧
      (H.line (i + 2)).outward = sinh (H.length (i + 1)) • coord (H.vertex (i + 1)) -
        cosh (H.length (i + 1)) • (H.line i).outward := by
  have h₂ : i + 1 + 1 = i + 2 := add_assoc i 1 1
  have h₂₀ : (2 : Fin 6) ≠ 0 := by decide +kernel
  have h₂₁ : (2 : Fin 6) ≠ 1 := by decide +kernel
  have h₁₂ : (1 : Fin 6) ≠ 2 := h₂₁.symm
  have h₁₃ : (1 : Fin 6) ≠ 2 + 1 := by decide +kernel
  have hnext : H.vertex (i + 2) ∈ (H.line (i + 1)).carrier := by
    rw [← h₂]
    exact H.end_mem (i + 1)
  have hright : (H.line (i + 1)).Perpendicular (H.line (i + 2)) := by
    rw [← h₂]
    exact H.right_angle (i + 1)
  have hsM := H.strict_side i (i + 2)
    (fun h => h₂₀ (add_left_cancel (h.trans (add_zero i).symm)))
    (fun h => h₂₁ (add_left_cancel h))
  have hsN := H.strict_side (i + 2) (i + 1)
    (fun h => h₁₂ (add_left_cancel h))
    (fun h => h₁₃ (add_left_cancel (h.trans (add_assoc _ _ _))))
  have he := outward_boost (H.line (i + 1)) (H.line i) (H.line (i + 2))
    (H.start_mem (i + 1)) (H.end_mem i) hnext (H.start_mem (i + 2))
    ((form_comm _ _).trans (H.right_angle i)) hright hsM hsN
  simpa only [RightAngledHexagon.length, h₂] using he

/-- Buser 2.4.1(i) for consecutive sides `a, γ, b, α, c, β`.
The calculation compares the two normal-frame expressions for the same
matrix entry, which is the one used in Buser's generalized triangle identity. -/
theorem hexagon_cosine (H : RightAngledHexagon) :
    cosh (H.length 4) = sinh (H.length 0) * sinh (H.length 2) * cosh (H.length 1) -
      cosh (H.length 0) * cosh (H.length 2) := by
  have ha : (H.line 5).outward = sinh (H.length 0) • coord (H.vertex 1) -
      cosh (H.length 0) • (H.line 1).outward := (H.side_boost 5).2.1
  have hb : (H.line 3).outward = sinh (H.length 2) • coord (H.vertex 2) -
      cosh (H.length 2) • (H.line 1).outward := (H.side_boost 1).2.2
  have hc : form (H.line 3).outward (H.line 5).outward = -cosh (H.length 4) :=
    (H.side_boost 3).1
  have h₁ : form (coord (H.vertex 1)) (H.line 1).outward = 0 := H.start_mem 1
  have h₂ : form (H.line 1).outward (coord (H.vertex 2)) = 0 :=
    (form_comm _ _).trans (H.end_mem 1)
  have hγ : cosh (dist (H.vertex 1) (H.vertex 2)) = cosh (H.length 1) := rfl
  rw [form_comm (H.line 3).outward (H.line 5).outward, ha, hb] at hc
  simp only [form_sub_left, form_sub_right, form_smul_left, form_smul_right,
    h₁, h₂, (H.line 1).unit, form_coord, hγ,
    mul_zero, mul_one, mul_neg, sub_zero, zero_sub] at hc
  nlinarith only [hc]

end Bolza.HyperbolicPolygons.Hexagon
