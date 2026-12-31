/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.AreaResponseVariance
import Bolza.KYBall.AreaResponseMemberData
import Bolza.KYBall.Budgets
import Bolza.KYBall.HarmonicWP

noncomputable section

namespace Bolza.KYBall.AreaResponseVarianceMember

open GluedCurve MeasureTheory WPNativeBolzaEvaluation
open AreaResponseVarianceAlgebra AreaResponseVarianceMoments AreaResponseVariance
open scoped BigOperators ENNReal

variable {G : Geometry} {A : ThinPartAmbientL2.Cover G.group G.disjoint}

private theorem s_nonneg (G : Geometry) (p : Space) : 0 ≤ Inputs.S G p :=
  Finset.sum_nonneg fun i _ => _root_.sq_nonneg ‖Inputs.mu G i p‖

private theorem basis_meas (G : Geometry) (i : Fin 3) :
    Measurable (fun p => ‖Inputs.mu G i p‖ ^ 2) := by
  rw [Inputs.mu_eq_nativeMu]
  exact (T3NativeAnalyticInputsBoundEq.measurable G (TraceQuadSlot.e i) 0).norm.pow_const 2

theorem s_memLp (P : Inputs.Frame G A) (inp : Inputs.Bounds P) :
    MemLp (Inputs.S G) 2 (BolzaSpectralInput.nativeVolume G) := by
  letI : IsFiniteMeasure (BolzaSpectralInput.nativeVolume G) :=
    AreaResponseMemberData.volume_finite G
  have hm : Measurable (Inputs.S G) := by
    let f (i : Fin 3) (p : Space) := ‖Inputs.mu G i p‖ ^ 2
    have he : Inputs.S G = f 0 + f 1 + f 2 := by
      funext p
      change (∑ i : Fin 3, f i p) = f 0 p + f 1 p + f 2 p
      exact Fin.sum_univ_three (fun i => f i p)
    rw [he]
    exact ((basis_meas G 0).add (basis_meas G 1)).add (basis_meas G 2)
  apply MemLp.of_bound (μ := BolzaSpectralInput.nativeVolume G)
    hm.aestronglyMeasurable (2 * (0.378 : ℝ) ^ 2)
  filter_upwards [inp.beltrami] with p hp
  rwa [Real.norm_eq_abs, abs_of_nonneg (s_nonneg G p)]

private theorem basis_square_integral (G : Geometry) (i : Fin 3) :
    (∫ p, ‖Inputs.mu G i p‖ ^ 2 ∂BolzaSpectralInput.nativeVolume G) = 1 := by
  rw [AreaResponseMemberData.volume_eq_atlas G, Inputs.mu_eq_nativeMu]
  have h := HarmonicWP.normalized_wpNormSq G i
  rw [HarmonicBasis.mu, T3QuadraticDictionary.wpNormSq] at h
  exact h

theorem s_integral (P : Inputs.Frame G A) (inp : Inputs.Bounds P) :
    (∫ p, Inputs.S G p ∂BolzaSpectralInput.nativeVolume G) = 3 := by
  letI := AreaResponseMemberData.volume_finite G
  have hi (i : Fin 3) :
      Integrable (fun p => ‖Inputs.mu G i p‖ ^ 2) (BolzaSpectralInput.nativeVolume G) := by
    apply ((s_memLp P inp).integrable (by norm_num)).mono' (basis_meas G i).aestronglyMeasurable
    exact ae_of_all _ fun p => by
      rw [Real.norm_eq_abs, abs_of_nonneg (_root_.sq_nonneg _)]
      exact Finset.single_le_sum (fun j _ => _root_.sq_nonneg ‖Inputs.mu G j p‖)
        (Finset.mem_univ i)
  change (∫ p, ∑ i : Fin 3, ‖Inputs.mu G i p‖ ^ 2 ∂BolzaSpectralInput.nativeVolume G) = _
  rw [integral_finsetSum Finset.univ (fun i _ => hi i)]
  simp only [basis_square_integral, Fin.sum_univ_three] <;> norm_num

theorem variance_of_upstream (P : Inputs.Frame G A) (inp : Inputs.Bounds P)
    (hS : S_B) {x y : Triple} (hs : T3NativeAnalyticInputsBoundEq.bound x y < 1)
    {t : ℝ} (ht : 0 < t) (hr : TraceQuadSlot.sq x + TraceQuadSlot.sq y = t ^ 2)
    (hArea : Reference.ReferenceArea G) {wPlus wMinus : Space → ℝ}
    (hm : Moments (BolzaSpectralInput.nativeVolume G) (Inputs.S G) Budgets.round)
    (hp : Parts (BolzaSpectralInput.nativeVolume G) (Inputs.S G) (Surface.w G x y)
      wPlus wMinus Budgets.round x y) :
    Inputs.l2 G (Budgets.w0 G x y t) < 0.315 * t ^ 2 := by
  letI := AreaResponseMemberData.volume_finite G
  have hw := AreaResponseMemberData.w_memLp G hS x y hs
  have hSi := s_memLp P inp
  have hMean : (∫ p, Surface.w G x y p ∂BolzaSpectralInput.nativeVolume G) = t ^ 2 := by
    rw [AreaResponseMemberData.w_integral, Finset.sum_add_distrib]
    exact hr
  exact strict_of_moments (pow_pos ht 2) hr hArea hMean (hw.integrable (by norm_num))
    hw.integrable_sq (ae_of_all _ (s_nonneg G)) inp.beltrami (hSi.integrable (by norm_num))
    hSi.integrable_sq (s_integral P inp) hm hp

end Bolza.KYBall.AreaResponseVarianceMember
