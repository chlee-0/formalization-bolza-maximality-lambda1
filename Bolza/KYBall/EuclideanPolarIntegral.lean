/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Mathlib.MeasureTheory.Integral.CircleAverage
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Integral.PolarCoord

noncomputable section

namespace Bolza.KYBall.EuclideanPolarIntegral

open Complex MeasureTheory Metric Real Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

private theorem angular_interval (F : ℂ → E) (t : ℝ) :
    (∫ θ in -π..π, F (circleMap 0 t θ)) = (2 * π) • circleAverage F 0 t := by
  have hp : Function.Periodic (fun θ => F (circleMap 0 t θ)) (2 * π) :=
    fun θ => congrArg F (periodic_circleMap 0 t θ)
  have hshift := hp.intervalIntegral_add_eq (-π) 0
  have hend : -π + 2 * π = π := by ring
  simp only [hend, zero_add] at hshift
  rw [hshift, circleAverage_def, smul_smul,
    mul_inv_cancel₀ (by positivity : (2 * π : ℝ) ≠ 0), one_smul]

/-- Polar Fubini on the open Euclidean disk. -/
theorem integral_eq_circleAverage {F : ℂ → E} {s : ℝ} (hs : 0 ≤ s)
    (hF : IntegrableOn F (ball (0 : ℂ) s)) :
    (∫ u in ball (0 : ℂ) s, F u) =
      ∫ t in (0 : ℝ)..s, (2 * π * t) • circleAverage F 0 t := by
  rw [← integral_indicator measurableSet_ball,
    (hF.integrable_indicator measurableSet_ball).integral_eq_integral_circleMap 0,
    intervalIntegral.integral_of_le hs, integral_Ioc_eq_integral_Ioo]
  have hset : Ioi (0 : ℝ) ∩ Iio s = Ioo 0 s := Ioi_inter_Iio
  rw [← hset, ← setIntegral_indicator measurableSet_Iio]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  have ht₀ : 0 < t := mem_Ioi.mp ht
  by_cases hts : t < s
  · have he (θ : ℝ) : (ball (0 : ℂ) s).indicator F (circleMap 0 t θ) =
        F (circleMap 0 t θ) :=
      indicator_of_mem (mem_ball_zero_iff.2 (by rwa [norm_circleMap_zero, abs_of_pos ht₀])) _
    simp only [he, angular_interval, indicator_of_mem (show t ∈ Iio s from hts), smul_smul]
    rw [mul_comm t]
  · have he (θ : ℝ) : (ball (0 : ℂ) s).indicator F (circleMap 0 t θ) = 0 :=
      indicator_of_notMem (fun h => hts
        (by simpa only [norm_circleMap_zero, abs_of_pos ht₀] using mem_ball_zero_iff.1 h)) _
    simp only [he, intervalIntegral.integral_zero, smul_zero,
      indicator_of_notMem (show t ∉ Iio s from hts)]

end Bolza.KYBall.EuclideanPolarIntegral
