/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.NativeChamberSchwarzGerms
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Exact normalization of the Gamma constants in the three runner charts. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.NativeChamberSchwarzGerms.Chart

open Real Set

variable (q : Chart)

local notation "a₀" => q.a
local notation "b₀" => q.b
local notation "c₀" => q.c
local notation "d₀" => (1 - c₀)
local notation "u₀" => (c₀ - a₀)
local notation "v₀" => (c₀ - b₀)
local notation "s₀" => (c₀ - a₀ - b₀)
local notation "e₀" => q.c₂
local notation "sinπ" => (fun x : ℝ => sin (π * x))

/-- The two literal connection coefficients used in the runner. -/
def connectionA : ℝ := Gamma e₀ * Gamma (e₀ - a₀ - b₀) / (Gamma (e₀ - a₀) * Gamma (e₀ - b₀))

def connectionB : ℝ := Gamma e₀ * Gamma (a₀ + b₀ - e₀) / (Gamma a₀ * Gamma b₀)

def k1 : ℝ := -(Gamma u₀ * Gamma v₀) / (Gamma c₀ * Gamma s₀)

def k2 : ℝ := -(Gamma (a₀ + 1 - c₀) * Gamma (b₀ + 1 - c₀)) /
  (Gamma (1 - c₀) * Gamma (a₀ + b₀ + 1 - c₀))

def sineRatio : ℝ := sinπ a₀ * sinπ b₀ / (sinπ u₀ * sinπ v₀)

def gammaScale : ℝ := Gamma e₀ * Gamma c₀ / (Gamma a₀ * Gamma b₀)

def k3 : ℝ := sqrt q.sineRatio * q.gammaScale

def cA : ℝ := q.k1 + q.connectionA

def cB : ℝ := q.k2 * q.connectionB ^ 2

private theorem parameters_unit : a₀ ∈ Ioo 0 1 ∧ b₀ ∈ Ioo 0 1 ∧ c₀ ∈ Ioo 0 1 ∧
    u₀ ∈ Ioo 0 1 ∧ v₀ ∈ Ioo 0 1 ∧ s₀ ∈ Ioo 0 1 := by
  cases q <;> norm_num [Set.mem_Ioo, a, b, c, alpha₂, alpha₃, order, secondOrder, thirdOrder]

private theorem complementary (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) : 0 < 1 - x :=
  sub_pos.mpr hx.2

private theorem c₂_eq : e₀ = 1 - s₀ := by unfold c₂; ring

private theorem connectionA_complements :
    q.connectionA = Gamma e₀ * Gamma d₀ / (Gamma (1 - v₀) * Gamma (1 - u₀)) := by
  unfold connectionA
  rw [show e₀ - a₀ - b₀ = d₀ by unfold c₂; ring,
    show e₀ - a₀ = 1 - v₀ by unfold c₂; ring,
    show e₀ - b₀ = 1 - u₀ by unfold c₂; ring]

private theorem sine_complement : sinπ u₀ * sinπ v₀ - sinπ a₀ * sinπ b₀ = sinπ c₀ * sinπ s₀ := by
  have h₁ := Real.cos_sub (π * u₀) (π * v₀)
  have h₂ := Real.cos_add (π * u₀) (π * v₀)
  have h₃ := Real.cos_sub (π * b₀) (π * a₀)
  have h₄ := Real.cos_add (π * b₀) (π * a₀)
  have h₅ := Real.cos_sub (π * c₀) (π * s₀)
  have h₆ := Real.cos_add (π * c₀) (π * s₀)
  rw [show π * u₀ - π * v₀ = π * b₀ - π * a₀ by ring] at h₁
  rw [show π * u₀ + π * v₀ = π * c₀ + π * s₀ by ring] at h₂
  rw [show π * b₀ + π * a₀ = π * c₀ - π * s₀ by ring] at h₄
  nlinarith only [h₁, h₂, h₃, h₄, h₅, h₆]

private theorem sineRatio_pos : 0 < q.sineRatio := by
  obtain ⟨ha, hb, _, hu, hv, _⟩ := q.parameters_unit
  exact div_pos (mul_pos (ThinPartVertexChartConstants.sine_positive _ ha.1 ha.2)
    (ThinPartVertexChartConstants.sine_positive _ hb.1 hb.2))
    (mul_pos (ThinPartVertexChartConstants.sine_positive _ hu.1 hu.2)
      (ThinPartVertexChartConstants.sine_positive _ hv.1 hv.2))

private theorem connectionA_pos : 0 < q.connectionA := by
  obtain ⟨_, _, hc, hu, hv, hs⟩ := q.parameters_unit
  rw [q.connectionA_complements, q.c₂_eq]
  exact div_pos (mul_pos (Gamma_pos_of_pos (complementary _ hs)) (Gamma_pos_of_pos (complementary _ hc)))
    (mul_pos (Gamma_pos_of_pos (complementary _ hv)) (Gamma_pos_of_pos (complementary _ hu)))

private theorem gammaScale_pos : 0 < q.gammaScale := by
  obtain ⟨ha, hb, hc, _, _, hs⟩ := q.parameters_unit
  unfold gammaScale
  rw [q.c₂_eq]
  exact div_pos (mul_pos (Gamma_pos_of_pos (complementary _ hs)) (Gamma_pos_of_pos hc.1))
    (mul_pos (Gamma_pos_of_pos ha.1) (Gamma_pos_of_pos hb.1))

private theorem reflection_ratio : -q.k1 / q.connectionA = sinπ c₀ * sinπ s₀ / (sinπ u₀ * sinπ v₀) := by
  obtain ⟨_, _, hc, hu, hv, hs⟩ := q.parameters_unit
  have href (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) : Gamma x * Gamma (1 - x) * sinπ x = π :=
    ThinPartVertexChartConstants.reflection_product x hx.1 hx.2
  have hsin := mul_ne_zero (ThinPartVertexChartConstants.sine_positive _ hu.1 hu.2).ne'
    (ThinPartVertexChartConstants.sine_positive _ hv.1 hv.2).ne'
  apply (div_eq_div_iff q.connectionA_pos.ne' hsin).2
  rw [k1, q.connectionA_complements, q.c₂_eq]
  field_simp [(Gamma_pos_of_pos hc.1).ne', (Gamma_pos_of_pos hs.1).ne',
    (Gamma_pos_of_pos (complementary _ hu)).ne', (Gamma_pos_of_pos (complementary _ hv)).ne']
  calc
    _ = (Gamma u₀ * Gamma (1 - u₀) * sinπ u₀) * (Gamma v₀ * Gamma (1 - v₀) * sinπ v₀) := by ring
    _ = π * π := by rw [href _ hu, href _ hv]
    _ = (Gamma c₀ * Gamma (1 - c₀) * sinπ c₀) * (Gamma s₀ * Gamma (1 - s₀) * sinπ s₀) := by
      rw [href _ hc, href _ hs]
    _ = _ := by ring

/-- The subtraction in the runner has positive remainder in each chart. -/
theorem cA_eq : q.cA = q.connectionA * q.sineRatio := by
  obtain ⟨_, _, _, hu, hv, _⟩ := q.parameters_unit
  have hden := mul_ne_zero (ThinPartVertexChartConstants.sine_positive _ hu.1 hu.2).ne'
    (ThinPartVertexChartConstants.sine_positive _ hv.1 hv.2).ne'
  have hr := (div_eq_div_iff q.connectionA_pos.ne' hden).1 q.reflection_ratio
  unfold cA sineRatio
  rw [← mul_div_assoc]
  apply (eq_div_iff hden).2
  linear_combination q.connectionA * q.sine_complement - hr

theorem cA_pos : 0 < q.cA := by rw [q.cA_eq]; exact mul_pos q.connectionA_pos q.sineRatio_pos

private theorem k2_connectionA : q.k2 * q.connectionA = -1 := by
  obtain ⟨_, _, hc, hu, hv, hs⟩ := q.parameters_unit
  rw [k2, q.connectionA_complements, show a₀ + 1 - c₀ = 1 - u₀ by ring,
    show b₀ + 1 - c₀ = 1 - v₀ by ring, show a₀ + b₀ + 1 - c₀ = e₀ by unfold c₂; ring,
    q.c₂_eq]
  field_simp [(Gamma_pos_of_pos (complementary _ hc)).ne', (Gamma_pos_of_pos (complementary _ hs)).ne',
    (Gamma_pos_of_pos (complementary _ hu)).ne', (Gamma_pos_of_pos (complementary _ hv)).ne']
  <;> ring

private theorem connectionB_scaled : d₀ * q.connectionB = -q.gammaScale := by
  obtain ⟨ha, hb, hc, _, _, _⟩ := q.parameters_unit
  have hn : -d₀ ≠ 0 := neg_ne_zero.mpr (complementary _ hc).ne'
  have hG := Gamma_add_one (s := -d₀) hn
  rw [show -d₀ + 1 = c₀ by ring] at hG
  rw [connectionB, gammaScale, show a₀ + b₀ - e₀ = -d₀ by unfold c₂; ring]
  field_simp [(Gamma_pos_of_pos ha.1).ne', (Gamma_pos_of_pos hb.1).ne']
  linear_combination Gamma e₀ * hG

/-- The three literal constants are coupled by the Schwarz normalization. -/
theorem coupled_constants : q.k3 ^ 2 = -d₀ ^ 2 * q.cA * q.cB := by
  have hB := congrArg (fun x : ℝ => x ^ 2) q.connectionB_scaled
  simp only [mul_pow, neg_sq] at hB
  rw [k3, mul_pow, sq_sqrt q.sineRatio_pos.le, q.cA_eq, cB]
  calc
    _ = q.sineRatio * (d₀ ^ 2 * q.connectionB ^ 2) := by rw [hB]
    _ = -d₀ ^ 2 * (q.connectionA * q.sineRatio) * (q.k2 * q.connectionB ^ 2) := by
      calc
        _ = -q.sineRatio * (d₀ ^ 2 * q.connectionB ^ 2) * (q.k2 * q.connectionA) := by
          rw [q.k2_connectionA]; ring
        _ = _ := by ring

theorem k3_pos : 0 < q.k3 := mul_pos (sqrt_pos.2 q.sineRatio_pos) q.gammaScale_pos

theorem cB_neg : q.cB < 0 := by
  obtain ⟨_, _, hc, _, _, _⟩ := q.parameters_unit
  have hd := complementary _ hc
  by_contra! hcB
  have hn := mul_nonneg (mul_nonneg (sq_nonneg d₀) q.cA_pos.le) hcB
  have he := q.coupled_constants
  have hp := sq_pos_of_pos q.k3_pos
  nlinarith only [hn, he, hp]

def diskScale : ℝ := sqrt (-q.cB / q.cA)

theorem diskScale_pos : 0 < q.diskScale := sqrt_pos.2 (div_pos (neg_pos.mpr q.cB_neg) q.cA_pos)

/-- The positive scale gives the literal numerator in all three charts. -/
theorem diskScale_mul : q.diskScale * d₀ * q.cA = q.k3 := by
  obtain ⟨_, _, hc, _, _, _⟩ := q.parameters_unit
  have hs : q.diskScale ^ 2 = -q.cB / q.cA :=
    sq_sqrt (div_nonneg (neg_nonneg.mpr q.cB_neg.le) q.cA_pos.le)
  have hnon := mul_nonneg (mul_nonneg q.diskScale_pos.le (complementary _ hc).le) q.cA_pos.le
  have he : (q.diskScale * d₀ * q.cA) ^ 2 = q.k3 ^ 2 := by
    rw [q.coupled_constants, mul_pow, mul_pow, hs]
    field_simp [q.cA_pos.ne'] <;> ring
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with heq | heq
  · exact heq
  · linarith [q.k3_pos]

/-- The center-normalized Schwarz quotient on its ordinary slit. -/
def quotient (z : ℂ) : ℂ :=
  (q.diskScale : ℂ) * z ^ (1 - (c₀ : ℂ)) * q.upperEuler z / q.lowerEuler z

/-- The exact ramified coordinate gives the same quotient when the
principal root is used on the ordinary chart. -/
theorem ramified_agrees (z : ℂ) :
    q.ramifiedDisk q.diskScale (z ^ (1 - (c₀ : ℂ))) = q.quotient z := by
  have hn : q.order ≠ 0 := by cases q <;> decide
  have hd : 1 - (c₀ : ℂ) = (q.order : ℂ)⁻¹ := by
    cases q <;> norm_num [Chart.c, Chart.order]
  have hp : (z ^ (1 - (c₀ : ℂ))) ^ q.order = z := by
    rw [hd]
    exact Complex.cpow_nat_inv_pow z hn
  rw [ramifiedDisk, hp, quotient, mul_div_assoc]

/-- The normalized, nondegenerate disk germ at a ramified chart center. -/
theorem normalized_ramified_derivative :
    HasDerivAt (q.ramifiedDisk q.diskScale) (q.diskScale : ℂ) 0 ∧ (q.diskScale : ℂ) ≠ 0 :=
  ⟨q.ramified_hasDerivAt q.diskScale, Complex.ofReal_ne_zero.mpr q.diskScale_pos.ne'⟩

open Complex in
open ThinPartVertexDensityFactor (power power_ne) in
/-- The three literal runner numerators are the derivatives of the
normalized Schwarz quotients on their Euler half-planes. -/
theorem quotient_hasDerivAt (z : ℂ) (hz : z.re < 1) (hcut : z ∈ slitPlane)
    (hh : q.lowerEuler z ≠ 0) :
    HasDerivAt q.quotient
      ((q.k3 : ℂ) * z ^ (-(c₀ : ℂ)) /
        ((q.cA : ℂ) * q.lowerEuler z ^ 2 * power (1-z) (e₀ : ℂ))) z := by
  have hp := (hasDerivAt_id z).cpow_const (c := 1 - (c₀ : ℂ)) hcut
  have hH := (q.upper_analytic z hz).differentiableAt.hasDerivAt
  have h := (q.lower_analytic z hz).differentiableAt.hasDerivAt
  have hd := (((hp.const_mul (q.diskScale : ℂ)).mul hH).div h hh)
  have hpow : z ^ (1 - (c₀ : ℂ)) = z ^ (-(c₀ : ℂ)) * z := by
    rw [show 1 - (c₀ : ℂ) = -(c₀ : ℂ) + 1 by ring, cpow_add _ _ (slitPlane_ne_zero hcut), cpow_one]
  have he : HasDerivAt q.quotient
      ((q.diskScale : ℂ) * z ^ (-(c₀ : ℂ)) * q.wronskian z / q.lowerEuler z ^ 2) z := by
    convert hd using 1 <;> first | rfl | skip
    simp only [id_eq, mul_one, Pi.mul_apply, wronskian,
      show 1 - (c₀ : ℂ) - 1 = -(c₀ : ℂ) by ring, hpow]
    ring
  have hs := congrArg (fun x : ℝ => (x : ℂ)) q.diskScale_mul
  push_cast at hs
  convert he using 1 <;> first | rfl | skip
  rw [q.wronskian_formula z hz, ← hs]
  field_simp [hh, Complex.ofReal_ne_zero.mpr q.cA_pos.ne', power_ne]
  <;> ring

end Bolza.NativeChamberSchwarzGerms.Chart

#print axioms Bolza.NativeChamberSchwarzGerms.Chart.cA_eq
#print axioms Bolza.NativeChamberSchwarzGerms.Chart.coupled_constants
#print axioms Bolza.NativeChamberSchwarzGerms.Chart.diskScale_pos
#print axioms Bolza.NativeChamberSchwarzGerms.Chart.diskScale_mul
#print axioms Bolza.NativeChamberSchwarzGerms.Chart.ramified_agrees
#print axioms Bolza.NativeChamberSchwarzGerms.Chart.normalized_ramified_derivative
#print axioms Bolza.NativeChamberSchwarzGerms.Chart.quotient_hasDerivAt
