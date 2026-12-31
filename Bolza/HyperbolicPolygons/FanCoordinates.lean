/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.HyperbolicPolygons.Area

@[expose] public section
noncomputable section

namespace Bolza.HyperbolicPolygons.FanCoordinates
open scoped UpperHalfPlane
open Lines Hexagon Area
open ThinPartFermi (Plane)
open ThinPartNativeHalfspaces (coordinates coordinates_injective)
open ThinPartTriangleSquare (determinant)

/-- The affine score of a point on the supporting line is zero. -/
theorem score_eq_zero (L : GeodesicLine) {z : ℍ} (hz : z ∈ L.carrier) :
    affineScore L (coordinates z) = 0 := (carrier_iff_equation L z).mp hz

theorem vertex_score_nonpos (H : RightAngledHexagon) (i j : Fin 6) :
    affineScore (H.line i) (coordinates (H.vertex j)) ≤ 0 := by
  rw [score_eq]
  exact mul_nonpos_of_nonpos_of_nonneg (H.vertex_in_halfPlane i j)
    (mul_nonneg (by norm_num) (H.vertex j).im_pos.le)

theorem vertex_score_neg (H : RightAngledHexagon) (i j : Fin 6)
    (hji : j ≠ i) (hj : j ≠ i + 1) :
    affineScore (H.line i) (coordinates (H.vertex j)) < 0 := by
  rw [score_eq]
  exact mul_neg_of_neg_of_pos (H.strict_side i j hji hj)
    (mul_pos (by norm_num) (H.vertex j).im_pos)

theorem region_score_nonpos (H : RightAngledHexagon) {z : ℍ}
    (hz : z ∈ region H) (i : Fin 6) :
    affineScore (H.line i) (coordinates z) ≤ 0 := by
  rw [score_eq]
  exact mul_nonpos_of_nonpos_of_nonneg (Set.mem_iInter.mp hz i)
    (mul_nonneg (by norm_num) z.im_pos.le)

/-- The determinant with a fixed base on a supporting line is proportional
to its affine score. This form avoids any division by a side coordinate. -/
theorem det_mul_score (L : GeodesicLine) {p q : ℍ}
    (hp : p ∈ L.carrier) (hq : q ∈ L.carrier) (x y : ℍ) :
    determinant p q x * affineScore L (coordinates y) =
      determinant p q y * affineScore L (coordinates x) := by
  have hp' := score_eq_zero L hp
  have hq' := score_eq_zero L hq
  unfold determinant affineScore at *
  let X := (coordinates q).1 - (coordinates p).1
  let Y := (coordinates q).2 - (coordinates p).2
  let x₁ := (coordinates x).1 - (coordinates p).1
  let x₂ := (coordinates x).2 - (coordinates p).2
  let y₁ := (coordinates y).1 - (coordinates p).1
  let y₂ := (coordinates y).2 - (coordinates p).2
  change (X * x₂ - Y * x₁) * _ = (X * y₂ - Y * y₁) * _
  linear_combination (norm := skip)
    -(x₁ * y₂ - x₂ * y₁) * hq' +
      ((x₁ * y₂ - x₂ * y₁) + (X * x₂ - Y * x₁) - (X * y₂ - Y * y₁)) * hp'
  dsimp only [X, Y, x₁, x₂, y₁, y₂]
  ring

/-- A positive signed determinant on the inner side of an edge transfers
to the entire inward half-plane, with strictness in its interior. -/
theorem oriented_det_nonneg (L : GeodesicLine) {p q x y : ℍ} (e : ℝ)
    (hp : p ∈ L.carrier) (hq : q ∈ L.carrier)
    (hx : affineScore L (coordinates x) < 0)
    (hy : affineScore L (coordinates y) ≤ 0)
    (hd : 0 < e * determinant p q x) : 0 ≤ e * determinant p q y := by
  have hm := det_mul_score L hp hq x y
  have hneg := mul_nonpos_of_nonneg_of_nonpos hd.le hy
  by_contra! h
  have hpos := mul_pos_of_neg_of_neg h hx
  nlinarith only [hneg, hpos, congrArg (fun t : ℝ => e * t) hm]

theorem oriented_det_pos (L : GeodesicLine) {p q x y : ℍ} (e : ℝ)
    (hp : p ∈ L.carrier) (hq : q ∈ L.carrier)
    (hx : affineScore L (coordinates x) < 0)
    (hy : affineScore L (coordinates y) < 0)
    (hd : 0 < e * determinant p q x) : 0 < e * determinant p q y := by
  have hm := det_mul_score L hp hq x y
  have hneg := mul_neg_of_pos_of_neg hd hy
  by_contra! h
  have hpos := mul_nonneg_of_nonpos_of_nonpos h hx.le
  nlinarith only [hneg, hpos, congrArg (fun t : ℝ => e * t) hm]

theorem score_on_spoke (L : GeodesicLine) {p q z : ℍ} {t : ℝ}
    (hz : coordinates z = (1-t) • coordinates p + t • coordinates q) :
    affineScore L (coordinates z) =
      (1-t) * affineScore L (coordinates p) + t * affineScore L (coordinates q) := by
  rw [hz, score_affine_two]

theorem spoke_score_nonpos (H : RightAngledHexagon) {p q z : ℍ} (j : Fin 6)
    (hp : p ∈ region H) (hq : q ∈ region H) (hz : z ∈ ThinPartFanMeasure.spoke p q) :
    affineScore (H.line j) (coordinates z) ≤ 0 := by
  obtain ⟨t, ht, ht', he⟩ := hz
  rw [score_on_spoke (H.line j) he]
  exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht') (region_score_nonpos H hp j))
    (mul_nonpos_of_nonneg_of_nonpos ht (region_score_nonpos H hq j))

theorem vertex_in_region (H : RightAngledHexagon) (i : Fin 6) : H.vertex i ∈ region H :=
  Set.mem_iInter.mpr (fun j => H.vertex_in_halfPlane j i)

theorem score_on_side (H : RightAngledHexagon) (i : Fin 6) {z : ℍ} (hz : z ∈ H.side i) :
    affineScore (H.line i) (coordinates z) = 0 :=
  score_eq_zero _ (H.side_subset_line i hz)

end Bolza.HyperbolicPolygons.FanCoordinates
