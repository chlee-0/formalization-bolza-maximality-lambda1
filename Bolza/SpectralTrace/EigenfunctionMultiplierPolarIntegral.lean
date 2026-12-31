/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Mathlib.MeasureTheory.Integral.CircleAverage
import TauCeti.MeasureTheory.Integral.PolarCoord

@[expose] public section

noncomputable section

namespace Bolza.SpectralTrace.EigenfunctionMultiplierPolarIntegral

open Complex MeasureTheory Real Set

set_option profiler true in
/-- Polar Fubini with an angular integral supported on the positive cutoff interval. -/
theorem integral_of_angular_slices {G : ℂ → ℂ} (hG : Integrable G) {s : ℝ} {A : ℝ → ℂ}
    (hinside : ∀ t ∈ Ioo 0 s, (∫ θ in -π..π, G (circleMap 0 t θ)) = A t)
    (houtside : ∀ t, 0 < t → s ≤ t → (∫ θ in -π..π, G (circleMap 0 t θ)) = 0) :
    (∫ u : ℂ, G u) = ∫ t in Ioo 0 s, t • A t := by
  rw [hG.integral_eq_integral_circleMap 0]
  have hset : Ioi (0 : ℝ) ∩ Iio s = Ioo 0 s := rfl
  rw [← hset, ← setIntegral_indicator measurableSet_Iio]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  change t • (∫ θ in -π..π, G (circleMap 0 t θ)) =
    (Iio s).indicator (fun u => u • A u) t
  by_cases hcut : t < s
  · rw [indicator_of_mem (show t ∈ Iio s from hcut), hinside t ⟨ht, hcut⟩]
  · rw [indicator_of_notMem (show t ∉ Iio s from hcut), houtside t ht (le_of_not_gt hcut),
      smul_zero]

end Bolza.SpectralTrace.EigenfunctionMultiplierPolarIntegral
