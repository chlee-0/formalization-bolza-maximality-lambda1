/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.MetricPants.LiftedSupports
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.TorusSideHandleIdealLimits

open Filter HyperbolicPolygons.Lines HyperbolicPolygons.Hexagon
open PaperSkeleton.MetricPants.LiftedSupports ThinPartNativeHalfspaces
open scoped UpperHalfPlane Topology

private theorem endpoint_coefficients {Z : ℝ → ℂ} (hZ : ∀ t, Complex.normSq (Z t) ≠ 0)
    (hbot : Tendsto Z atBot (𝓝 0)) (htop : Tendsto (fun t => (Z t)⁻¹) atTop (𝓝 0))
    {A B D : ℝ} (hs : ∀ t, 0 ≤ A * (Z t).re + B * Complex.normSq (Z t) + D) :
    0 ≤ B ∧ 0 ≤ D := by
  have hre : Tendsto Complex.re (𝓝 (0 : ℂ)) (𝓝 ((0 : ℂ).re)) :=
    Complex.continuous_re.continuousAt
  have hsq : Tendsto Complex.normSq (𝓝 (0 : ℂ)) (𝓝 (Complex.normSq 0)) :=
    Complex.continuous_normSq.continuousAt
  have hb₁ := hre.comp hbot
  have hb₂ := hsq.comp hbot
  have hb : Tendsto (fun t => A * (Z t).re + B * Complex.normSq (Z t) + D) atBot (𝓝 D) := by
    simpa only [Function.comp_apply, Complex.zero_re, Complex.normSq_zero, mul_zero, zero_add]
      using (((tendsto_const_nhds (x := A)).mul hb₁).add
        ((tendsto_const_nhds (x := B)).mul hb₂)).add (tendsto_const_nhds (x := D))
  have ht₁ := hre.comp htop
  have ht₂ := hsq.comp htop
  have ht : Tendsto (fun t => A * ((Z t)⁻¹).re + B +
      D * Complex.normSq ((Z t)⁻¹)) atTop (𝓝 B) := by
    simpa only [Function.comp_apply, Complex.zero_re, Complex.normSq_zero, mul_zero,
      zero_add, add_zero] using (((tendsto_const_nhds (x := A)).mul ht₁).add
        (tendsto_const_nhds (x := B))).add ((tendsto_const_nhds (x := D)).mul ht₂)
  refine ⟨ge_of_tendsto' ht (fun t => ?_), ge_of_tendsto' hb hs⟩
  have hpos : 0 < Complex.normSq (Z t) :=
    lt_of_le_of_ne (Complex.normSq_nonneg _) (hZ t).symm
  rw [Complex.inv_re, Complex.normSq_inv]
  have he : (A * ((Z t).re / Complex.normSq (Z t)) + B + D * (Complex.normSq (Z t))⁻¹) *
      Complex.normSq (Z t) = A * (Z t).re + B * Complex.normSq (Z t) + D := by
    field_simp [hZ t]
    <;> ring
  by_contra! hn
  have hneg := mul_neg_of_neg_of_pos hn hpos
  rw [he] at hneg
  exact (hs t).not_gt hneg

/-- In coordinates where the deck axis is vertical, the ideal endpoints
of the lift put that axis in every selected closed half-plane. -/
theorem vertical_score_nonneg (L : GeodesicLine) (z : ℍ) (W : ℝ → ℍ)
    (hbot : Tendsto (fun t => (W t : ℂ)) atBot (𝓝 0))
    (htop : Tendsto (fun t => (W t : ℂ)⁻¹) atTop (𝓝 0))
    (hs : ∀ t, 0 ≤ orientedScore z L (coordinates (W t)))
    (w : ℍ) (hw : w.re = 0) : 0 ≤ orientedScore z L (coordinates w) := by
  let s := affineScore L (coordinates z)
  let A := s * (2 * L.outward.1)
  let B := s * (L.outward.2.1 - L.outward.2.2)
  let D := -(s * (L.outward.2.1 + L.outward.2.2))
  have hnorm (v : ℍ) : Complex.normSq (v : ℂ) = v.re ^ 2 + v.im ^ 2 := by
    change Complex.normSq (v : ℂ) = (v : ℂ).re ^ 2 + (v : ℂ).im ^ 2
    rw [Complex.normSq_apply] <;> ring
  have hscore (v : ℍ) : orientedScore z L (coordinates v) =
      A * (v : ℂ).re + B * Complex.normSq (v : ℂ) + D := by
    rw [hnorm]
    change s * (2 * L.outward.1 * v.re +
        (L.outward.2.1 - L.outward.2.2) * (v.re ^ 2 + v.im ^ 2) -
        (L.outward.2.1 + L.outward.2.2)) = A * v.re + B * (v.re ^ 2 + v.im ^ 2) + D
    dsimp only [A, B, D]
    ring
  obtain ⟨hB, hD⟩ := endpoint_coefficients (fun t => (W t).normSq_ne_zero) hbot htop
    (fun t => hscore (W t) ▸ hs t)
  rw [hscore]
  change 0 ≤ A * w.re + B * Complex.normSq (w : ℂ) + D
  rw [hw, mul_zero, zero_add]
  exact add_nonneg (mul_nonneg hB (Complex.normSq_nonneg _)) hD

end Bolza.TorusSideHandleIdealLimits
