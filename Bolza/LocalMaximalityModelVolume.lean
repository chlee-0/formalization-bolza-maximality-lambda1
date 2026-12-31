/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.LocalMaximalityModelAtlas
@[expose] public section
noncomputable section
set_option autoImplicit false
namespace Bolza.LocalMaximalityModelVolume
open MeasureTheory Set
open scoped ENNReal
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

theorem map_equiv_density (e : X ≃ᵐ Y) (μ : Measure X) (f : X → ℝ≥0∞) :
    Measure.map e (μ.withDensity f) = (Measure.map e μ).withDensity (f ∘ e.symm) := by
  apply Measure.ext
  intro s hs
  rw [Measure.map_apply e.measurable hs,withDensity_apply _ (e.measurable hs),
    withDensity_apply _ hs,Measure.restrict_map e.measurable hs,
    lintegral_map_equiv _ e]
  simp only [Function.comp_apply,e.symm_apply_apply]
theorem map_equiv_supported (e : X ≃ᵐ Y) (μ : Measure X) (V : Set X)
    (hV : MeasurableSet V) (f : X → ℝ≥0∞) (g : Y → ℝ≥0∞)
    (hfg : ∀ x ∈ V, g (e x) = f x) :
    Measure.map e ((μ.withDensity f).restrict V) =
      ((Measure.map e μ).withDensity g).restrict (e '' V) := by
  have hW : MeasurableSet (e '' V) := e.measurableEmbedding.measurableSet_image.mpr hV
  have H : Measure.map e ((μ.withDensity f).restrict V) =
      (Measure.map e (μ.withDensity f)).restrict (e '' V) := by
    rw [Measure.restrict_map e.measurable hW]
    simp only [Set.preimage_image_eq _ e.injective]
  rw [H,map_equiv_density,restrict_withDensity hW,restrict_withDensity hW]
  apply withDensity_congr_ae
  filter_upwards [ae_restrict_mem hW] with y hy
  obtain ⟨x,hx,rfl⟩ := hy
  simpa only [Function.comp_apply,e.symm_apply_apply] using (hfg x hx).symm
end Bolza.LocalMaximalityModelVolume
