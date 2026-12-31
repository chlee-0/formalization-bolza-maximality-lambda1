/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.HyperbolicPants.Gluing
public import Bolza.HyperbolicPolygons.Existence
public import Bolza.HyperbolicPolygons.FanCoverage
import Bolza.ThetaFamily.Dumbbell.NativeFrames

@[expose] public section
noncomputable section

namespace Bolza.HyperbolicPants.Lengths
open HyperbolicPolygons.Hexagon
open Gluing
open HyperbolicPolygons.Coordinates (Vec coord form)
open HyperbolicPolygons.Lines (GeodesicLine)
open HyperbolicPolygons.FanCoverage (orientation orientation_pos_zero)
open ThetaFamily.Reflection (conjugation)
open scoped UpperHalfPlane

private def mirrorNormal (v : Vec) : Vec := (-v.1, v.2.1, v.2.2)

private theorem mirror_form (v w : Vec) :
    form (mirrorNormal v) (mirrorNormal w) = form v w := by
  simp only [form, mirrorNormal, neg_mul_neg]

private theorem coord_mirror (z : ℍ) :
    coord (conjugation z) = mirrorNormal (coord z) := by
  change ((-z.re) / z.im, ((-z.re) ^ 2 + z.im ^ 2 - 1) / (2 * z.im),
      ((-z.re) ^ 2 + z.im ^ 2 + 1) / (2 * z.im)) =
    (-(z.re / z.im), (z.re ^ 2 + z.im ^ 2 - 1) / (2 * z.im),
      (z.re ^ 2 + z.im ^ 2 + 1) / (2 * z.im))
  rw [neg_div, neg_sq]

private def mirrorLine (L : GeodesicLine) : GeodesicLine :=
  ⟨mirrorNormal L.outward, (mirror_form _ _).trans L.unit⟩

private theorem mirror_score (L : GeodesicLine) (z : ℍ) :
    form (coord (conjugation z)) (mirrorLine L).outward = form (coord z) L.outward := by
  rw [coord_mirror]
  exact mirror_form _ _

private def mirror (H : RightAngledHexagon) : RightAngledHexagon where
  vertex i := conjugation (H.vertex i)
  line i := mirrorLine (H.line i)
  start_mem i := (mirror_score _ _).trans (H.start_mem i)
  end_mem i := (mirror_score _ _).trans (H.end_mem i)
  right_angle i := (mirror_form _ _).trans (H.right_angle i)
  strict_side i j hj hk := (mirror_score _ _).trans_lt (H.strict_side i j hj hk)

private theorem mirror_length (H : RightAngledHexagon) (i : Fin 6) :
    (mirror H).length i = H.length i :=
  conjugation.dist_eq _ _

private theorem mirror_orientation (H : RightAngledHexagon) :
    orientation (mirror H) = -orientation H :=
  ThetaFamily.Dumbbell.NativeFrames.determinant_conjugation _ _ _

/-- Choose the labelled hexagon with the three prescribed half-cuff lengths. -/
theorem exists_hexagon (l : Fin 3 → ℝ) (hl : ∀ i, 0 < l i) :
    ∃ H : RightAngledHexagon, ∀ i, H.length (cuffIndex i) = l i / 2 := by
  have hhalf (i : Fin 3) : 0 < l i / 2 := div_pos (hl i) (by norm_num)
  obtain ⟨H, h₀, h₁, h₂⟩ := HyperbolicPolygons.Existence.exists_rightAngledHexagon
    (l 0 / 2) (l 1 / 2) (l 2 / 2) (hhalf 0) (hhalf 1) (hhalf 2)
  refine ⟨H, fun i => ?_⟩
  fin_cases i
  · exact h₀
  · exact h₁
  · exact h₂

/-- The cuff-length witness can be taken with positive labelled orientation. -/
theorem exists_hexagon_positive (l : Fin 3 → ℝ) (hl : ∀ i, 0 < l i) :
    ∃ H : RightAngledHexagon, (∀ i, H.length (cuffIndex i) = l i / 2) ∧
      0 < orientation H := by
  obtain ⟨H, h⟩ := exists_hexagon l hl
  by_cases hp : 0 < orientation H
  · exact ⟨H, h, hp⟩
  · have hn : orientation H < 0 :=
      lt_of_le_of_ne (le_of_not_gt hp) (mul_self_pos.mp (orientation_pos_zero H))
    refine ⟨mirror H, fun i => (mirror_length H _).trans (h i), ?_⟩
    rw [mirror_orientation]
    exact neg_pos.mpr hn

/-- The positive labelled hexagon chosen for these cuff lengths. -/
def hexagon (l : Fin 3 → ℝ) (hl : ∀ i, 0 < l i) : RightAngledHexagon :=
  (exists_hexagon_positive l hl).choose

theorem hexagon_length (l : Fin 3 → ℝ) (hl : ∀ i, 0 < l i) (i : Fin 3) :
    (hexagon l hl).length (cuffIndex i) = l i / 2 :=
  (exists_hexagon_positive l hl).choose_spec.1 i

theorem hexagon_orientation (l : Fin 3 → ℝ) (hl : ∀ i, 0 < l i) :
    0 < orientation (hexagon l hl) :=
  (exists_hexagon_positive l hl).choose_spec.2

/-- The pants associated with the positive, labelled full cuff lengths. -/
abbrev Y (l : Fin 3 → ℝ) (hl : ∀ i, 0 < l i) := Pants (hexagon l hl)

end Bolza.HyperbolicPants.Lengths

#print axioms Bolza.HyperbolicPants.Lengths.exists_hexagon_positive
#print axioms Bolza.HyperbolicPants.Lengths.hexagon_length
#print axioms Bolza.HyperbolicPants.Lengths.hexagon_orientation
