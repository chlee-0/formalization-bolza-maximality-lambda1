/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.KYLegendreCenterBracket
import Bolza.KYBall.KYLegendreOrderedRule
import Bolza.KYBall.KYLegendreSourceJets

/-!
Two dyadic enclosure rows of the corrected Legendre rule on [-1,1].
The generic adapter keeps the nodes and integral weights of the actual rule.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Bolza.KYBall.KYLegendreDyadicRows

open Set Polynomial
open ThinPartVertexLegendreOrthogonality (ordinary)
open ThinPartVertexLegendreRoots (nodes)
open ThinPartVertexLegendreQuadrature (weight)
open ThinPartVertexRationalBrackets (ordinaryQ ordinaryQ_map eval_cast)
open KYLegendreSourceJets (homogeneous fastCoefficient jetCoefficients jetScale
  jetMass source_jet_homogeneous first_abs_at_ratio derivative_band_of_mass)
open KYLegendreCenterBracket (rule_node_weight_of_center)
open KYLegendreOrderedRule (exists_ordered_rule)

def rootDen : ℤ := 2 ^ 96
def bandDen : ℤ := 2 ^ 48

/-- The columns `c`, `l`, `u`, `wlo`, and `whi` of one source row. -/
structure Row where
  c : ℤ
  l : ℤ
  u : ℤ
  wlo : ℤ
  whi : ℤ

def radius : ℚ := 1 / (rootDen : ℚ)
def Row.center (row : Row) : ℚ := (row.c : ℚ) / (rootDen : ℚ)
def Row.slopeLo (row : Row) : ℚ := (row.l : ℚ) / (bandDen : ℚ)
def Row.slopeHi (row : Row) : ℚ := (row.u : ℚ) / (bandDen : ℚ)
def Row.weightLo (row : Row) : ℚ := (row.wlo : ℚ) / (bandDen : ℚ)
def Row.weightHi (row : Row) : ℚ := (row.whi : ℚ) / (bandDen : ℚ)

def signNumerator (n : ℕ) (x : ℤ) : ℤ :=
  homogeneous (n + 1) (fastCoefficient n) (rootDen - x) (2 * rootDen)

def Row.centerJet (row : Row) (n : ℕ) : ℚ :=
  (|homogeneous n (jetCoefficients 1 (fastCoefficient n)) (rootDen - row.c)
    (2 * rootDen)| : ℚ) / (jetScale n 1 rootDen : ℚ)

/-- The finite premises of a single row. The two weight inequalities retain
the respective inner and outer distances of this same root bracket. -/
structure Checks (n : ℕ) (H : ℤ) (row : Row) : Prop where
  sign : signNumerator n (row.c - 1) * signNumerator n (row.c + 1) < 0
  inside : |row.center| + radius < 1
  slope_pos : 0 < row.slopeLo
  slope_lo : row.slopeLo ≤ row.centerJet n - (H : ℚ) * radius
  slope_hi : row.centerJet n + (H : ℚ) * radius ≤ row.slopeHi
  weight_lo : row.weightLo ≤
    2 / ((1 - (max (|row.center| - radius) 0) ^ 2) * row.slopeHi ^ 2)
  weight_hi : 2 / ((1 - (|row.center| + radius) ^ 2) * row.slopeLo ^ 2) ≤ row.weightHi

private theorem rootDen_pos : 0 < rootDen := by norm_num [rootDen]

private theorem radius_pos : 0 < radius := by norm_num [radius, rootDen]

private theorem sign_scale_pos (n : ℕ) : (0 : ℚ) < (jetScale n 0 rootDen : ℚ) := by
  have hD : (0 : ℚ) < (rootDen : ℚ) := by exact_mod_cast rootDen_pos
  unfold jetScale
  push_cast
  positivity

private theorem eval_ratio (n : ℕ) (x : ℤ) :
    (ordinaryQ n).eval ((x : ℚ) / (rootDen : ℚ)) =
      (signNumerator n x : ℚ) / (jetScale n 0 rootDen : ℚ) := by
  apply (eq_div_iff (sign_scale_pos n).ne').mpr
  simpa only [Function.iterate_zero, id_eq, pow_zero, one_mul, Nat.sub_zero,
    jetCoefficients, signNumerator] using source_jet_homogeneous n 0 x rootDen rootDen_pos.ne'

private theorem real_sign (n : ℕ) (row : Row)
    (hs : signNumerator n (row.c - 1) * signNumerator n (row.c + 1) < 0) :
    (ordinary n).eval ((row.center : ℝ) - (radius : ℝ)) *
      (ordinary n).eval ((row.center : ℝ) + (radius : ℝ)) < 0 := by
  have hl : (row.center : ℝ) - (radius : ℝ) =
      ((((row.c - 1 : ℤ) : ℚ) / (rootDen : ℚ) : ℚ) : ℝ) := by
    simp only [Row.center, radius, Rat.cast_div, Rat.cast_sub, Rat.cast_intCast, Rat.cast_one,
      Int.cast_sub, Int.cast_one, sub_div]
  have hu : (row.center : ℝ) + (radius : ℝ) =
      ((((row.c + 1 : ℤ) : ℚ) / (rootDen : ℚ) : ℚ) : ℝ) := by
    simp only [Row.center, radius, Rat.cast_div, Rat.cast_add, Rat.cast_intCast, Rat.cast_one,
      Int.cast_add, Int.cast_one, add_div]
  rw [hl, hu, ← ordinaryQ_map, eval_cast, eval_cast]
  have hq : (ordinaryQ n).eval (((row.c - 1 : ℤ) : ℚ) / (rootDen : ℚ)) *
      (ordinaryQ n).eval (((row.c + 1 : ℤ) : ℚ) / (rootDen : ℚ)) < 0 := by
    rw [eval_ratio, eval_ratio, div_mul_div_comm]
    exact div_neg_of_neg_of_pos (by exact_mod_cast hs)
      (mul_pos (sign_scale_pos n) (sign_scale_pos n))
  exact_mod_cast hq

private theorem real_band (n : ℕ) (H : ℤ) (row : Row) (hMass : jetMass n 2 ≤ H)
    (h : Checks n H row) :
    ∀ t ∈ Icc ((row.center : ℝ) - (radius : ℝ)) ((row.center : ℝ) + (radius : ℝ)),
      (row.slopeLo : ℝ) ≤ |(ordinary n).derivative.eval t| ∧
        |(ordinary n).derivative.eval t| ≤ (row.slopeHi : ℝ) := by
  have hR : |(row.center : ℝ)| + (radius : ℝ) < 1 := by exact_mod_cast h.inside
  have hr : (0 : ℝ) < (radius : ℝ) := by exact_mod_cast radius_pos
  have hJet : |(ordinary n).derivative.eval (row.center : ℝ)| = (row.centerJet n : ℝ) := by
    simpa only [Row.center, Row.centerJet, Rat.cast_div, Rat.cast_abs, Rat.cast_intCast] using
      first_abs_at_ratio n row.c rootDen rootDen_pos
  apply derivative_band_of_mass n _ _ row.center radius H
  · constructor <;> linarith only [hR, hr, neg_abs_le (row.center : ℝ), le_abs_self (row.center : ℝ)]
  · linarith only [hR, neg_abs_le (row.center : ℝ)]
  · linarith only [hR, le_abs_self (row.center : ℝ)]
  · exact le_rfl
  · exact le_rfl
  · exact_mod_cast hMass
  · rw [hJet]
    exact_mod_cast h.slope_lo
  · rw [hJet]
    exact_mod_cast h.slope_hi

/-- A checked row encloses one actual rule node and its integral weight. -/
theorem row_enclosure (n : ℕ) (hn : 0 < n) (H : ℤ) (row : Row)
    (hMass : jetMass n 2 ≤ H) (h : Checks n H row) :
    ∃ j : Fin n, nodes n j ∈
      Ioo ((row.center : ℝ) - (radius : ℝ)) ((row.center : ℝ) + (radius : ℝ)) ∧
      weight n (nodes n) j ∈ Icc (row.weightLo : ℝ) (row.weightHi : ℝ) := by
  apply rule_node_weight_of_center n hn
    row.center radius row.slopeLo row.slopeHi row.weightLo row.weightHi
  · exact_mod_cast radius_pos
  · exact_mod_cast h.inside
  · exact_mod_cast h.slope_pos
  · exact real_sign n row h.sign
  · exact real_band n H row hMass h
  · have hw : (row.weightLo : ℝ) ≤
        ((2 / ((1 - (max (|row.center| - radius) 0) ^ 2) * row.slopeHi ^ 2) : ℚ) : ℝ) := by
      exact_mod_cast h.weight_lo
    simpa only [Rat.cast_div, Rat.cast_sub, Rat.cast_pow, Rat.cast_mul, Rat.cast_max,
      Rat.cast_abs, Rat.cast_zero, Rat.cast_one, Rat.cast_ofNat] using hw
  · have hw : ((2 / ((1 - (|row.center| + radius) ^ 2) * row.slopeLo ^ 2) : ℚ) : ℝ) ≤
        (row.weightHi : ℝ) := by
      exact_mod_cast h.weight_hi
    simpa only [Rat.cast_div, Rat.cast_add, Rat.cast_sub, Rat.cast_pow, Rat.cast_mul,
      Rat.cast_abs, Rat.cast_one, Rat.cast_ofNat] using hw

/-- A complete checked table can be used in the exact quadrature order. -/
theorem ordered_enclosure (n : ℕ) (hn : 0 < n) (H : ℤ) (rows : Fin n → Row)
    (hMass : jetMass n 2 ≤ H) (h : ∀ i, Checks n H (rows i))
    (hsep : ∀ i j : Fin n, i < j → (rows i).center + radius ≤ (rows j).center - radius) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i : Fin n, nodes n (σ i) ∈
      Ioo (((rows i).center : ℝ) - (radius : ℝ)) (((rows i).center : ℝ) + (radius : ℝ)) ∧
      weight n (nodes n) (σ i) ∈ Icc ((rows i).weightLo : ℝ) ((rows i).weightHi : ℝ) := by
  apply exists_ordered_rule
    (fun i => ((rows i).center : ℝ) - (radius : ℝ))
    (fun i => ((rows i).center : ℝ) + (radius : ℝ))
    (fun i => (rows i).weightLo) (fun i => (rows i).weightHi)
  · intro i j hij
    exact_mod_cast hsep i j hij
  · exact fun i => row_enclosure n hn H (rows i) hMass (h i)

def mass11 : ℤ := 2449032300

/-- Source index 5, the zero center. -/
def row11Zero : Row := ⟨0, 761961558048767, 761961558048769, 76821582444563, 76821582444564⟩

/-- Source index 6, the smallest positive center. -/
def row11Positive : Row :=
  ⟨21355408964400084296474134208, 806338392776522, 806338392776523, 73972903045476, 73972903045477⟩

theorem mass11_check : jetMass 11 2 ≤ mass11 := by
  decide +kernel

theorem row11Zero_check : Checks 11 mass11 row11Zero := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

theorem row11Positive_check : Checks 11 mass11 row11Positive := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

theorem row11Zero_enclosure :
    ∃ j : Fin 11, nodes 11 j ∈
      Ioo ((row11Zero.center : ℝ) - (radius : ℝ)) ((row11Zero.center : ℝ) + (radius : ℝ)) ∧
      weight 11 (nodes 11) j ∈ Icc (row11Zero.weightLo : ℝ) (row11Zero.weightHi : ℝ) :=
  row_enclosure 11 (by norm_num) mass11 row11Zero mass11_check row11Zero_check

theorem row11Positive_enclosure :
    ∃ j : Fin 11, nodes 11 j ∈
      Ioo ((row11Positive.center : ℝ) - (radius : ℝ))
        ((row11Positive.center : ℝ) + (radius : ℝ)) ∧
      weight 11 (nodes 11) j ∈ Icc (row11Positive.weightLo : ℝ) (row11Positive.weightHi : ℝ) :=
  row_enclosure 11 (by norm_num) mass11 row11Positive mass11_check row11Positive_check

end Bolza.KYBall.KYLegendreDyadicRows
