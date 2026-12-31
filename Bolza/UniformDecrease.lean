/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

@[expose] public section
namespace Bolza.UniformDecrease

/-- The mass is derived to be positive before the Rayleigh quotient is used. -/
theorem rayleigh_of_deficit_neg {K G Λ : ℝ} (hK : 0 ≤ K) (hΛ : 0 < Λ)
    (hD : K - Λ * G < 0) : 0 < G ∧ K / G < Λ := by
  have hG : 0 < G := by
    by_contra hn
    have hp := mul_nonpos_of_nonneg_of_nonpos hΛ.le (le_of_not_gt hn)
    linarith
  exact ⟨hG, (div_lt_iff₀ hG).mpr (by nlinarith)⟩

/-- Negative trace gives an actual diagonal test with positive mass. -/
theorem trace_witness {n : Type*} [Fintype n] (K G : n → ℝ) (Λ : ℝ) (hΛ : 0 < Λ)
    (hK : ∀ i, 0 ≤ K i) (htrace : ∑ i, (K i - Λ * G i) < 0) :
    ∃ i, 0 < G i ∧ K i / G i < Λ := by
  have hneg : ∃ i, K i - Λ * G i < 0 := by
    by_contra hn
    have hall : ∀ i, 0 ≤ K i - Λ * G i := fun i =>
      le_of_not_gt (fun hi => hn ⟨i, hi⟩)
    have hs := Finset.sum_nonneg (fun i (_ : i ∈ Finset.univ) => hall i)
    exact (not_lt_of_ge hs) htrace
  obtain ⟨i, hi⟩ := hneg
  exact ⟨i, rayleigh_of_deficit_neg (hK i) hΛ hi⟩

/-- Positive leading margins yield one positive radius, without choosing a ray. -/
theorem exists_radius {c d e₂ A B C e₃ W : ℝ} (hc : 0 < c) (he₂ : e₂ < d)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) (he₃ : 0 ≤ e₃) (hW : 0 ≤ W) :
    ∃ R : ℝ, 0 < R ∧ A * R + B * R ^ 2 + C * R ^ 3 < c ∧
      e₂ + e₃ * R + W * R ^ 2 < d := by
  let u := (c / 2) / (A + B + C + 1)
  let v := ((d - e₂) / 2) / (e₃ + W + 1)
  let R := min 1 (min u v)
  have hu : 0 < u := div_pos (by linarith) (by linarith)
  have hv : 0 < v := div_pos (by linarith) (by linarith)
  have hR : 0 < R := lt_min zero_lt_one (lt_min hu hv)
  have hR1 : R ≤ 1 := min_le_left _ _
  have hRu : R ≤ (c / 2) / (A + B + C + 1) :=
    (min_le_right _ _).trans (min_le_left _ _)
  have hRv : R ≤ ((d - e₂) / 2) / (e₃ + W + 1) :=
    (min_le_right _ _).trans (min_le_right _ _)
  have hcu := (le_div_iff₀ (show 0 < A + B + C + 1 by linarith)).mp hRu
  have hkv := (le_div_iff₀ (show 0 < e₃ + W + 1 by linarith)).mp hRv
  have hR2 : R ^ 2 ≤ R := by
    have h := mul_le_mul_of_nonneg_left hR1 hR.le
    nlinarith
  have hR3 : R ^ 3 ≤ R := by
    have h := mul_le_mul_of_nonneg_left hR1 (sq_nonneg R)
    nlinarith
  have hBR := mul_le_mul_of_nonneg_left hR2 hB
  have hCR := mul_le_mul_of_nonneg_left hR3 hC
  have hWR := mul_le_mul_of_nonneg_left hR2 hW
  exact ⟨R, hR, by nlinarith, by nlinarith⟩

/-- A single radius works for every normalized kernel/splitting direction.
Dcone is a selected test deficit, while Dkernel is the corrected triple's trace.
All coefficient and remainder bounds are explicit numerical/analytic inputs. -/
theorem two_region {t X Y η κ a m n d A B C e₂ e₃ W R Dcone Dkernel : ℝ}
    (ht : 0 < t) (htR : t ≤ R) (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (hunit : X ^ 2 + Y ^ 2 = 1) (hη : 0 ≤ η) (hκ : 0 < κ)
    (hκbound : κ ^ 2 * (1 + η ^ 2) ≤ η ^ 2)
    (ha : 0 ≤ a) (hn : 0 ≤ n) (hd : 0 < d)
    (hmargin : d * (1 + η ^ 2) ≤ m - n * η ^ 2)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) (he₃ : 0 ≤ e₃) (hW : 0 ≤ W)
    (hconeRadius : A * R + B * R ^ 2 + C * R ^ 3 < a * κ)
    (hkernelRadius : e₂ + e₃ * R + W * R ^ 2 < d)
    (hcone : η * X ≤ Y → Dcone ≤ -a * Y * t + A * t ^ 2 + B * t ^ 3 + C * t ^ 4)
    (hkernel : Y < η * X → Dkernel ≤ (-m * X ^ 2 + n * Y ^ 2 + e₂) * t ^ 2 +
      e₃ * t ^ 3 + W * t ^ 4) :
    (η * X ≤ Y ∧ Dcone < 0) ∨ (Y < η * X ∧ Dkernel < 0) := by
  have ht₂ := pow_le_pow_left₀ ht.le htR 2
  have ht₃ := pow_le_pow_left₀ ht.le htR 3
  have hAR := mul_le_mul_of_nonneg_left htR hA
  have hBR := mul_le_mul_of_nonneg_left ht₂ hB
  have hCR := mul_le_mul_of_nonneg_left ht₃ hC
  have heR := mul_le_mul_of_nonneg_left htR he₃
  have hWR := mul_le_mul_of_nonneg_left ht₂ hW
  by_cases hregion : η * X ≤ Y
  · left
    refine ⟨hregion, ?_⟩
    have hs := pow_le_pow_left₀ (mul_nonneg hη hX) hregion 2
    have heq : η ^ 2 * (X ^ 2 + Y ^ 2) = η ^ 2 := by rw [hunit, mul_one]
    have hlow : η ^ 2 ≤ (1 + η ^ 2) * Y ^ 2 := by nlinarith only [hs, heq]
    have hprod : (1 + η ^ 2) * κ ^ 2 ≤ (1 + η ^ 2) * Y ^ 2 := by
      nlinarith only [hκbound, hlow]
    have hpos : 0 < 1 + η ^ 2 := by nlinarith only [sq_nonneg η]
    have hYκ : κ ≤ Y := (sq_le_sq₀ hκ.le hY).mp (le_of_mul_le_mul_left hprod hpos)
    have hay := mul_le_mul_of_nonneg_left hYκ ha
    have hcoeff : -a * Y + A * t + B * t ^ 2 + C * t ^ 3 < 0 := by
      nlinarith only [hay, hconeRadius, hAR, hBR, hCR]
    have hneg := mul_neg_of_pos_of_neg ht hcoeff
    have hb := hcone hregion
    nlinarith only [hneg, hb]
  · right
    have hregion' : Y < η * X := lt_of_not_ge hregion
    refine ⟨hregion', ?_⟩
    have hs := pow_le_pow_left₀ hY hregion'.le 2
    have hunitLow : 1 ≤ (1 + η ^ 2) * X ^ 2 := by nlinarith only [hs, hunit]
    have hdLow := mul_le_mul_of_nonneg_left hunitLow hd.le
    have hdMargin := mul_le_mul_of_nonneg_right hmargin (sq_nonneg X)
    have hnSq := mul_le_mul_of_nonneg_left hs hn
    have hgap : d ≤ m * X ^ 2 - n * Y ^ 2 := by
      nlinarith only [hdLow, hdMargin, hnSq]
    have hcoeff : -m * X ^ 2 + n * Y ^ 2 + e₂ + e₃ * t + W * t ^ 2 < 0 := by
      nlinarith only [hgap, hkernelRadius, heR, hWR]
    have hneg := mul_neg_of_pos_of_neg (sq_pos_of_pos ht) hcoeff
    have hb := hkernel hregion'
    nlinarith only [hneg, hb]

/-- A genuine triple with nonnegative energy and negative deficit trace. -/
theorem triple_trace_model : ∃ i : Fin 3, 0 < (2 : ℝ) ∧ (1 : ℝ) / 2 < 1 := by
  exact trace_witness (fun _ : Fin 3 => (1 : ℝ)) (fun _ => (2 : ℝ)) 1
    (by norm_num) (by intro i; norm_num) (by norm_num)

/-- A nonvacuous polynomial model verifies uniformity on a whole punctured ball.
These model coefficients are not asserted to be the Bolza coefficients. -/
theorem polynomial_model {t X Y : ℝ} (ht : 0 < t) (htR : t ≤ 1 / 100)
    (hX : 0 ≤ X) (hY : 0 ≤ Y) (hunit : X ^ 2 + Y ^ 2 = 1) :
    ((1 / 2 : ℝ) * X ≤ Y ∧ -Y * t + t ^ 2 + t ^ 3 + t ^ 4 < 0) ∨
      (Y < (1 / 2 : ℝ) * X ∧ (-X ^ 2 + Y ^ 2 + 1 / 10) * t ^ 2 + t ^ 3 + t ^ 4 < 0) := by
  apply two_region (η := 1 / 2) (κ := 1 / 4) (a := 1) (m := 1) (n := 1)
    (d := 1 / 2) (A := 1) (B := 1) (C := 1) (e₂ := 1 / 10) (e₃ := 1) (W := 1)
    ht htR hX hY hunit <;> norm_num

end Bolza.UniformDecrease
