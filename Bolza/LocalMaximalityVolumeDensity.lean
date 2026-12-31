/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.LocalMaximalityDeformedMetric

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
namespace Bolza.LocalMaximalityVolumeDensity
open MeasureTheory Set
open scoped ENNReal ComplexConjugate

variable {X : Type*} [MeasurableSpace X]

theorem mono_measure (f : X → ℝ≥0∞) {μ ν : Measure X} (h : μ ≤ ν) :
    μ.withDensity f ≤ ν.withDensity f := by
  refine Measure.le_iff.mpr fun s hs => ?_
  rw [withDensity_apply _ hs,withDensity_apply _ hs]
  exact lintegral_mono' (Measure.restrict_mono (subset_refl s) h) (le_refl f)

theorem inverse_cancel (f : X → ℝ≥0∞) (hf : Measurable f)
    (h0 : ∀ x, f x ≠ 0) (ht : ∀ x, f x ≠ ∞) (μ : Measure X) :
    (μ.withDensity f).withDensity (fun x => (f x)⁻¹) = μ :=
  withDensity_inv_same hf (ae_of_all _ h0) (ae_of_all _ ht)

theorem inverse_cancel_reverse (f : X → ℝ≥0∞) (hf : Measurable f)
    (h0 : ∀ x, f x ≠ 0) (ht : ∀ x, f x ≠ ∞) (μ : Measure X) :
    (μ.withDensity (fun x => (f x)⁻¹)).withDensity f = μ := by
  simpa only [inv_inv] using inverse_cancel (fun x => (f x)⁻¹) hf.inv
    (fun x => by simp [ht x]) (fun x => by simp [h0 x]) μ

theorem density_iSup {ι : Sort*} (f : X → ℝ≥0∞) (hf : Measurable f)
    (h0 : ∀ x, f x ≠ 0) (ht : ∀ x, f x ≠ ∞) (μ : ι → Measure X) :
    (⨆ i, μ i).withDensity f = ⨆ i, (μ i).withDensity f := by
  apply le_antisymm
  · have H : (⨆ i, μ i) ≤ (⨆ i, (μ i).withDensity f).withDensity (fun x => (f x)⁻¹) := by
      apply iSup_le
      intro i
      rw [← inverse_cancel f hf h0 ht (μ i)]
      exact mono_measure _ (le_iSup (fun i => (μ i).withDensity f) i)
    have K := mono_measure f H
    rwa [inverse_cancel_reverse f hf h0 ht] at K
  · apply iSup_le
    intro i
    exact mono_measure f (le_iSup μ i)

theorem map_density {Y : Type*} [MeasurableSpace Y] (μ : Measure X)
    (ψ : X → Y) (hψ : AEMeasurable ψ μ) (f : Y → ℝ≥0∞) (hf : Measurable f) :
    Measure.map ψ (μ.withDensity (f ∘ ψ)) = (Measure.map ψ μ).withDensity f := by
  apply Measure.ext_of_lintegral
  intro g hg
  rw [lintegral_map' hg.aemeasurable
      (hψ.mono_ac (withDensity_absolutelyContinuous _ _))]
  change (∫⁻ a, (g ∘ ψ) a ∂μ.withDensity (f ∘ ψ)) = _
  rw [lintegral_withDensity_eq_lintegral_mul₀ (hf.comp_aemeasurable hψ)
      (hg.comp_aemeasurable hψ),
    lintegral_withDensity_eq_lintegral_mul _ hf hg,
    lintegral_map' (hf.mul hg).aemeasurable hψ]
  rfl

theorem supported_density {Y : Type*} [MeasurableSpace Y] (ν : Measure Y)
    (V : Set Y) (hV : MeasurableSet V) (ψ : Y → X)
    (hψ : AEMeasurable ψ (ν.restrict V)) (f : X → ℝ≥0∞) (hf : Measurable f)
    (J0 Jh : Y → ℝ≥0∞) (h0 : AEMeasurable J0 (ν.restrict V))
    (hJ : ∀ z ∈ V, Jh z = J0 z * f (ψ z)) :
    Measure.map ψ ((ν.withDensity Jh).restrict V) =
      (Measure.map ψ ((ν.withDensity J0).restrict V)).withDensity f := by
  rw [restrict_withDensity hV,restrict_withDensity hV]
  have H : (ν.restrict V).withDensity Jh =
      ((ν.restrict V).withDensity J0).withDensity (f ∘ ψ) := by
    rw [← withDensity_mul₀ h0 (hf.comp_aemeasurable hψ)]
    apply withDensity_congr_ae
    filter_upwards [ae_restrict_mem hV] with z hz
    exact hJ z hz
  rw [H]
  exact map_density _ ψ (hψ.mono_ac (withDensity_absolutelyContinuous _ _)) f hf

theorem complex_gram_scale (mu : ℂ) (q rho : ℝ) (v : Fin 2 → ℂ) :
    Matrix.det (fun a b : Fin 2 => q * rho *
      inner ℝ (v a + mu * conj (v a)) (v b + mu * conj (v b))) =
      (q * (1-‖mu‖^2))^2 * Matrix.det (fun a b : Fin 2 => rho * inner ℝ (v a) (v b)) := by
  rw [Matrix.det_fin_two,Matrix.det_fin_two]
  simp only [Complex.inner,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
    Complex.conj_re,Complex.conj_im,← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  ring

end Bolza.LocalMaximalityVolumeDensity
