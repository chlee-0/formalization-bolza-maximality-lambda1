/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.FirstEnclosureClose
import Bolza.KYBall.Margins

noncomputable section

namespace Bolza.KYBall.EnergyMargins

open WPNativeBolzaEvaluation

theorem k_sq_bound {t k : ℝ} (hk : 0 ≤ k) (hkt : k ≤ 0.535 * t) :
    k ^ 2 ≤ (0.535 : ℝ) ^ 2 * t ^ 2 := by
  nlinarith only [mul_nonneg (sub_nonneg.mpr hkt) (show 0 ≤ 0.535 * t + k by linarith)]

/-- The lower bound on the KY energy bracket, with the native first eigenvalue enclosure. -/
theorem bracket (G : Geometry) (A : ThinPartAmbientL2.Cover G.group G.disjoint)
    {t k H N b : ℝ} (hk : 0 ≤ k) (hkt : k ≤ 0.535 * t)
    (hH : H < 2.779) (hNlo : 0.336 < N) (hNhi : N < 0.337) (hb : 1.854 < b) :
    2.218 - 1.17 * t ^ 2 <
      2 * b - H + BolzaSpectralInput.lambdaB G A * N -
        k ^ 2 * (H + BolzaSpectralInput.lambdaB G A * N) := by
  let lam := BolzaSpectralInput.lambdaB G A
  have hl : 0 < lam := FirstEnclosureClose.first_pos G A
  obtain ⟨_, _, hlo, hhi, _, _, _⟩ := Margins.spectral_margins G A
  have hn := mul_lt_mul_of_pos_left hNlo hl
  have hn' := mul_lt_mul_of_pos_left hNhi hl
  have hp : 0 ≤ 2.779 + lam * 0.337 := by positivity
  have h₁ : k ^ 2 * (H + lam * N) ≤ k ^ 2 * (2.779 + lam * 0.337) :=
    mul_le_mul_of_nonneg_left (by linarith only [hH, hn']) (sq_nonneg k)
  have h₂ := mul_le_mul_of_nonneg_right (k_sq_bound hk hkt) hp
  have h₃ := mul_le_mul_of_nonneg_right hhi.le (sq_nonneg t)
  change 2.218 - 1.17 * t ^ 2 < 2 * b - H + lam * N - k ^ 2 * (H + lam * N)
  change 2.218 < 2 * 1.854 - 2.779 + lam * 0.336 at hlo
  change 0.535 ^ 2 * (2.779 + lam * 0.337) * t ^ 2 ≤ 1.17 * t ^ 2 at h₃
  nlinarith only [hlo, hb, hH, hn, h₁, h₂, h₃]

/-- The non-strict form includes the zero direction. -/
theorem corrected_norm {q r H b D : ℝ} (hq : 0 ≤ q) (hqr : q ≤ r)
    (hH : H < 2.779) (hb : 1.854 < b) (hD : D < 1.779) :
    (H - b) * q + D * r / 2 ≤ 1.82 * r := by
  have h₁ := mul_le_mul_of_nonneg_right (show H - b ≤ 0.925 by linarith only [hH, hb]) hq
  have h₂ := mul_le_mul_of_nonneg_left hqr (show (0 : ℝ) ≤ 0.925 by norm_num)
  have h₃ := mul_le_mul_of_nonneg_right hD.le (hq.trans hqr)
  have hr := hq.trans hqr
  linarith only [h₁, h₂, h₃, hr]

/-- The non-strict cost also applies at zero weight. -/
theorem removal_cost {t k δ Z : ℝ} (ht : t ≤ 0.3) (hkt : k ≤ 0.535 * t)
    (hk : 0 ≤ k) (hδ : 0 ≤ δ) (hZ : Z ≤ 1.82 * t ^ 2) :
    2 * (k * δ * Z) ≤ 0.59 * δ * t ^ 2 := by
  have h₁ := mul_le_mul_of_nonneg_left hZ (mul_nonneg hk hδ)
  have hk' : k ≤ 0.161 := by linarith only [ht, hkt]
  have h₂ := mul_le_mul_of_nonneg_right hk' (mul_nonneg hδ (sq_nonneg t))
  have h₃ := mul_nonneg hδ (sq_nonneg t)
  nlinarith only [h₁, h₂, h₃]

theorem cubic_cost {s D r : ℝ} (hs : 0 ≤ s) (hr : 0 ≤ r) (hD : D < 1.779) :
    (1 / 2 : ℝ) * 0.378 * s * D * r ≤ 0.35 * s * r := by
  have h := mul_le_mul_of_nonneg_right hD.le (mul_nonneg hs hr)
  nlinarith only [h, mul_nonneg hs hr]

end Bolza.KYBall.EnergyMargins

#print axioms Bolza.KYBall.EnergyMargins.bracket
