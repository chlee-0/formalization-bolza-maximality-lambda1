/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.HarmonicBasis

noncomputable section

namespace Bolza.KYBall.HarmonicWP

open Complex GluedCurve MeasureTheory WPNativeBolzaEvaluation
open scoped ComplexConjugate

private def selectedOfCoordinates (G : Geometry) (z : Fin 3 → ℂ) : Space → ℂ :=
  BeltramiEnergy.selected MeasurableFrame.canonicalCover (T3QuadraticDictionary.mu G z)

private theorem selectedOfCoordinates_mul (G : Geometry) (a : ℂ) (z : Fin 3 → ℂ) :
    selectedOfCoordinates G (fun n => a * z n) = fun p => a * selectedOfCoordinates G z p := by
  funext p
  obtain ⟨j, hj⟩ := MeasurableFrame.canonicalCover.mem_cell p
  unfold selectedOfCoordinates
  rw [BeltramiEnergy.selected_of_mem _ _ hj, BeltramiEnergy.selected_of_mem _ _ hj]
  simp only [T3QuadraticDictionary.mu_expansion, mul_assoc, Finset.mul_sum]

/-- The native WP Gram derives from the even sign changes and the signed cycle. -/
private theorem wp_coordinates (G : Geometry) (z w : Fin 3 → ℂ) :
    FormPullback.wp (LocalMaximalityCurveModelVolume.realAtlasVolume G.metric)
      (selectedOfCoordinates G z) (selectedOfCoordinates G w) =
      T3NativeWPUnits.weight G * ∑ n : Fin 3, (z n * conj (w n)).re := by
  letI := T3NativeWPMeasure.finite_native_volume G
  have h := SourceHermitian.coefficientForm_formula MeasurableFrame.canonicalCover
    G.rho G.compatible (T3NativeWPGram.rho_continuous G) G.positive
    (LocalMaximalityCurveModelVolume.realAtlasVolume G.metric)
    (T3NativeWPDensity.density_invariant G) (T3NativeWPGenerators.native_measurePreserving G)
    (T3QuadraticDictionary.quadraticCoordinates z) (T3QuadraticDictionary.quadraticCoordinates w)
  rw [QuadraticGram.coefficientForm_apply] at h
  change FormPullback.wp (LocalMaximalityCurveModelVolume.realAtlasVolume G.metric)
    (selectedOfCoordinates G z) (selectedOfCoordinates G w) =
      T3NativeWPUnits.weight G * ∑ n : Fin 3, (conj (z n) * conj (conj (w n))).re at h
  simpa only [conj_conj, mul_re, conj_re, conj_im, neg_mul, mul_neg] using h

private theorem wp_axis (G : Geometry) (i j : Fin 3) (u v : ℂ) :
    FormPullback.wp (LocalMaximalityCurveModelVolume.realAtlasVolume G.metric)
      (selectedOfCoordinates G (Pi.single i u)) (selectedOfCoordinates G (Pi.single j v)) =
      if i = j then T3NativeWPUnits.weight G * (u * conj v).re else 0 := by
  rw [wp_coordinates]
  classical
  by_cases hij : i = j
  · subst j
    rw [if_pos rfl]
    congr 1
    calc
      _ = ∑ n : Fin 3, if n = i then (u * conj v).re else 0 := by
        apply Finset.sum_congr rfl
        intro n _
        by_cases hn : n = i
        · subst n
          simp
        · simp [Pi.single_apply, hn, Ne.symm hn]
      _ = _ := by simp
  · rw [if_neg hij]
    have h : (∑ n : Fin 3,
        ((Pi.single i u : Fin 3 → ℂ) n * conj ((Pi.single j v : Fin 3 → ℂ) n)).re) = 0 := by
      apply Finset.sum_eq_zero
      intro n _
      by_cases hn : n = i
      · subst n
        simp [Pi.single_apply, hij, Ne.symm hij]
      · simp [Pi.single_apply, hn, Ne.symm hn]
    rw [h, mul_zero]

/-- The unnormalized KY coefficients, with the minus sign on the third axis. -/
def rawSelected (G : Geometry) (i : Fin 3) : Space → ℂ :=
  selectedOfCoordinates G (Pi.single i (T3Corrector.dt i : ℂ))

theorem scale_pos (G : Geometry) : 0 < HarmonicBasis.scale G :=
  inv_pos.mpr (T3NativeWPUnits.scale_pos G)

theorem selected_eq_scale (G : Geometry) (i : Fin 3) :
    HarmonicBasis.selected G i = fun p => (HarmonicBasis.scale G : ℂ) * rawSelected G i p := by
  change selectedOfCoordinates G (HarmonicBasis.coordinates G i) = _
  rw [rawSelected, ← selectedOfCoordinates_mul]
  congr 1
  funext n
  rw [HarmonicBasis.coordinates_apply]
  by_cases h : n = i
  · subst n
    simp
  · simp [Pi.single_apply, h, Ne.symm h]

theorem unnormalized_wp (G : Geometry) (i j : Fin 3) :
    FormPullback.wp (LocalMaximalityCurveModelVolume.realAtlasVolume G.metric)
      (rawSelected G i) (rawSelected G j) = if i = j then T3NativeWPUnits.weight G else 0 := by
  rw [rawSelected, rawSelected, wp_axis]
  by_cases h : i = j
  · subst j
    fin_cases i <;> norm_num [T3Corrector.dt, Complex.mul_re]
  · simp [h]

private def phase (ε : Fin 2) : ℂ := if ε = 0 then 1 else I

/-- The two real summands of the harmonic tangent space in the selected frame. -/
def sixSelected (G : Geometry) (i : Fin 3) (ε : Fin 2) : Space → ℂ :=
  fun p => (if ε = 0 then 1 else I) * HarmonicBasis.selected G i p

private theorem sixSelected_eq (G : Geometry) (i : Fin 3) (ε : Fin 2) :
    sixSelected G i ε = selectedOfCoordinates G
      (Pi.single i (phase ε * ((HarmonicBasis.scale G : ℂ) * (T3Corrector.dt i : ℂ)))) := by
  change (fun p => phase ε * selectedOfCoordinates G (HarmonicBasis.coordinates G i) p) = _
  rw [← selectedOfCoordinates_mul]
  congr 1
  funext n
  rw [HarmonicBasis.coordinates_apply]
  by_cases h : n = i
  · subst n
    simp
  · simp [Pi.single_apply, h, Ne.symm h]

private theorem axis_phase_pair (a : ℝ) (ε η : Fin 2) :
    ((phase ε * (a : ℂ)) * conj (phase η * (a : ℂ))).re = if ε = η then a ^ 2 else 0 := by
  fin_cases ε <;> fin_cases η <;> norm_num [phase, Complex.mul_re, Complex.mul_im] <;> ring

private theorem weight_scale_sq (G : Geometry) :
    T3NativeWPUnits.weight G * (HarmonicBasis.scale G) ^ 2 = 1 := by
  have h : 0 < T3NativeWPUnits.weight G := T3NativeWPGram.weight_positive G
  rw [HarmonicBasis.scale, inv_pow, Real.sq_sqrt h.le, mul_inv_cancel₀ h.ne']

/-- The native real WP product of the six unit axes is the identity. -/
theorem normalized_six_wp (G : Geometry) (i j : Fin 3) (ε η : Fin 2) :
    FormPullback.wp (LocalMaximalityCurveModelVolume.realAtlasVolume G.metric)
      (sixSelected G i ε) (sixSelected G j η) = if i = j ∧ ε = η then 1 else 0 := by
  rw [sixSelected_eq, sixSelected_eq, wp_axis]
  by_cases hij : i = j
  · subst j
    simp only [eq_self, true_and, if_true, ← Complex.ofReal_mul, axis_phase_pair]
    by_cases hεη : ε = η
    · simp only [if_pos hεη]
      fin_cases i <;> simpa [T3Corrector.dt] using weight_scale_sq G
    · simp [hεη]
  · simp [hij]

theorem normalized_wpNormSq (G : Geometry) (j : Fin 3) :
    WPNativeBeltramiField.wpNormSq (HarmonicBasis.mu G j).val G.metric
      (LocalMaximalityCurveModelVolume.realAtlasVolume G.metric) = 1 := by
  rw [HarmonicBasis.mu, HarmonicBasis.coordinates, T3NativeWPUnits.normalized_wpNormSq]
  classical
  calc
    _ = ∑ n : Fin 3, if n = j then (1 : ℝ) else 0 := by
      apply Finset.sum_congr rfl
      intro n _
      by_cases h : n = j
      · subst n
        simp
      · simp [Pi.single_apply, h, Ne.symm h]
    _ = 1 := by simp

end Bolza.KYBall.HarmonicWP
