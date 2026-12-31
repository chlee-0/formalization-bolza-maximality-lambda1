/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.SpectralTrace.EigenfunctionMultiplierCayleyMeasure

/-! The DL3 Cayley area formula restricted to a genuine hyperbolic disk. -/

noncomputable section

namespace Bolza.KYBall.CayleyRestriction

open MeasureTheory Metric Set
open scoped UpperHalfPlane
open ThinPartCayleySchwarz (fromDisk)
open WPDiskVolume (diskMeasure)
open SpectralTrace.EigenfunctionMultiplierCayleyMeasure (area_map fromDisk_aemeasurable)

private theorem diskMeasure_restrict (s : ℝ) :
    (diskMeasure 1).restrict (ball (0 : ℂ) (Real.tanh (s / 2))) =
      diskMeasure (Real.tanh (s / 2)) := by
  have hsub : ball (0 : ℂ) (Real.tanh (s / 2)) ⊆ ball 0 1 :=
    ball_subset_ball (Real.tanh_lt_one _).le
  unfold diskMeasure
  rw [restrict_withDensity measurableSet_ball, Measure.restrict_restrict measurableSet_ball,
    inter_eq_left.mpr hsub]

theorem fromDisk_ball_map (z : ℍ) (s : ℝ) :
    Measure.map (fromDisk z) (diskMeasure (Real.tanh (s / 2))) =
      (volume : Measure ℍ).restrict (ball z s) := by
  have hunit : ∀ᵐ u ∂diskMeasure 1, u ∈ ball (0 : ℂ) 1 := by
    unfold diskMeasure
    exact (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_ball)
  have hpre : fromDisk z ⁻¹' ball z s =ᵐ[diskMeasure 1]
      ball (0 : ℂ) (Real.tanh (s / 2)) := by
    apply Filter.eventuallyEqSet_iff.mpr
    filter_upwards [hunit] with u hu
    exact (WPDiskEmbedding.fromDisk_ball_iff z u (mem_ball_zero_iff.mp hu) s).trans
      mem_ball_zero_iff.symm
  rw [← area_map z, Measure.restrict_map_of_aemeasurable (fromDisk_aemeasurable z)
    measurableSet_ball, Measure.restrict_congr_set hpre, diskMeasure_restrict]

theorem fromDisk_ball_aemeasurable (z : ℍ) (s : ℝ) :
    AEMeasurable (fromDisk z) (diskMeasure (Real.tanh (s / 2))) := by
  rw [← diskMeasure_restrict]
  exact (fromDisk_aemeasurable z).mono_ac (Measure.absolutelyContinuous_of_le
    Measure.restrict_le_self)

end Bolza.KYBall.CayleyRestriction
