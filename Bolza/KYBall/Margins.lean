/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.FirstEnclosureSector
import Bolza.SpectralTrace.FirstEnclosureJoin
import Bolza.BolzaSpectralInputDefs

noncomputable section

namespace Bolza.KYBall.Margins

open WPNativeBolzaEvaluation

/-- Enclosure checks for the KY spectral margins.
`c = .974` and `k = .161` are outward bounds over the whole chart ball. -/
theorem spectral_margins_of_enclosure (G : Geometry) (A : ThinPartAmbientL2.Cover G.group G.disjoint)
    (hEnclosure : BolzaSpectralInput.lower ≤ BolzaSpectralInput.lambdaB G A ∧
      BolzaSpectralInput.lambdaB G A ≤ BolzaSpectralInput.upper) :
    BolzaSpectralInput.lambdaB G A < 4 ∧
      1.779 - 2 * 1.854 + 2.779 - BolzaSpectralInput.lambdaB G A * 0.336 < -0.439 ∧
      2.218 < 2 * 1.854 - 2.779 + BolzaSpectralInput.lambdaB G A * 0.336 ∧
      0.535 ^ 2 * (2.779 + BolzaSpectralInput.lambdaB G A * 0.337) < 1.17 ∧
      1 + 1 / ((1 - 0.161) * BolzaSpectralInput.lambdaB G A / (2 * (1 + 0.161))) ≤ 1.73 ∧
      2.15 < 0.974 * BolzaSpectralInput.lambdaB G A / 1.73 ∧
      BolzaSpectralInput.lambdaB G A < 3.85 := by
  obtain ⟨hl, hu⟩ := hEnclosure
  norm_num [BolzaSpectralInput.lower, BolzaSpectralInput.upper] at hl hu
  have hbLower : (1.38 : ℝ) <
      (1 - 0.161) * BolzaSpectralInput.lambdaB G A / (2 * (1 + 0.161)) := by
    apply (lt_div_iff₀ (by norm_num)).2
    linarith only [hl]
  have hb := (show (0 : ℝ) < 1.38 by norm_num).trans hbLower
  have hspectral : (2.15 : ℝ) < 0.974 * BolzaSpectralInput.lambdaB G A / 1.73 := by
    apply (lt_div_iff₀ (by norm_num)).2
    linarith only [hl]
  refine ⟨by linarith, by linarith, by linarith, by linarith, ?_, hspectral, by linarith⟩
  have hinv : 1 / ((1 - 0.161) * BolzaSpectralInput.lambdaB G A / (2 * (1 + 0.161)))
      ≤ 1.73 - 1 := by
    apply (div_le_iff₀ hb).2
    linarith only [hbLower]
  linarith only [hinv]

/-- The KY margins using the baseline spectral enclosure proof. -/
theorem spectral_margins (G : Geometry) (A : ThinPartAmbientL2.Cover G.group G.disjoint) :
    BolzaSpectralInput.lambdaB G A < 4 ∧
      1.779 - 2 * 1.854 + 2.779 - BolzaSpectralInput.lambdaB G A * 0.336 < -0.439 ∧
      2.218 < 2 * 1.854 - 2.779 + BolzaSpectralInput.lambdaB G A * 0.336 ∧
      0.535 ^ 2 * (2.779 + BolzaSpectralInput.lambdaB G A * 0.337) < 1.17 ∧
      1 + 1 / ((1 - 0.161) * BolzaSpectralInput.lambdaB G A / (2 * (1 + 0.161))) ≤ 1.73 ∧
      2.15 < 0.974 * BolzaSpectralInput.lambdaB G A / 1.73 ∧
      BolzaSpectralInput.lambdaB G A < 3.85 :=
  spectral_margins_of_enclosure G A (SpectralTrace.FirstEnclosureJoin.first_enclosure G A)

end Bolza.KYBall.Margins

#print axioms Bolza.KYBall.Margins.spectral_margins

set_option pp.fullNames true in
#print axioms Bolza.KYBall.Margins.spectral_margins_of_enclosure
