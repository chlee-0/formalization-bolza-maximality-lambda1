/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.SpectralTrace.ConvolutionLineTestBox

/-! The four normalized boxes, mass one, and two gains in regularity. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.SpectralTrace.ConvolutionLineTestSmooth

open MeasureTheory Set
open scoped Convolution ContDiff
open ConvolutionLineTest
open ConvolutionLineTestBox
open SigmaCapClassesProfile (halfHeight halfRadius height_nonneg)

private theorem lineTest_eq_convolution :
    lineTest = halfTest ⋆[M, volume] halfTest := rfl

private theorem halfTest_nonneg (t : ℝ) : 0 ≤ halfTest t :=
  mul_nonneg height_nonneg (le_max_left _ _)

private theorem halfTest_integrable : Integrable halfTest := by
  rw [← box_sq]
  exact box_integrable.integrable_convolution M box_integrable

theorem integral_lineTest : ∫ s : ℝ, lineTest s = 1 := by
  rw [lineTest_eq_convolution, ← box_sq, integral_convolution M
    (box_integrable.integrable_convolution M box_integrable)
    (box_integrable.integrable_convolution M box_integrable),
    integral_convolution M box_integrable box_integrable, integral_box]
  simp [ContinuousLinearMap.mul_apply']

private theorem existsAt_bound {f g : ℝ → ℝ} {B : ℝ} (hf : Integrable f)
    (hg : Measurable g) (hB : ∀ t, ‖g t‖ ≤ B) (s : ℝ) :
    ConvolutionExistsAt f g s M volume := by
  change Integrable (fun t => f t * g (s-t))
  refine (hf.norm.mul_const B).mono'
    (hf.aestronglyMeasurable.mul (hg.comp (measurable_const.sub measurable_id)).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun t => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hB _) (norm_nonneg _)

private theorem assoc_boxes (s : ℝ) :
    ((halfTest ⋆[M, volume] box) ⋆[M, volume] box) s =
      (halfTest ⋆[M, volume] halfTest) s := by
  have hbox : (fun t => ‖box t‖) = box :=
    funext fun t => Real.norm_of_nonneg (box_nonneg t)
  have hhalf : (fun t => ‖halfTest t‖) = halfTest :=
    funext fun t => Real.norm_of_nonneg (halfTest_nonneg t)
  have hnorm : ConvolutionExistsAt (fun t => ‖halfTest t‖)
      ((fun t => ‖box t‖) ⋆[M, volume] fun t => ‖box t‖) s M volume := by
    rw [hbox, hhalf, box_sq]
    exact existsAt_bound halfTest_integrable halfTest_continuous.measurable halfTest_bound s
  have hfg : ∀ᵐ t : ℝ ∂volume, ConvolutionExistsAt halfTest box t M volume :=
    Filter.Eventually.of_forall (existsAt_bound halfTest_integrable box_measurable box_bound)
  have hgk : ∀ᵐ t : ℝ ∂volume,
      ConvolutionExistsAt (fun x => ‖box x‖) (fun x => ‖box x‖) t M volume := by
    rw [hbox]
    exact Filter.Eventually.of_forall (existsAt_bound box_integrable box_measurable box_bound)
  calc
    _ = (halfTest ⋆[M, volume] (box ⋆[M, volume] box)) s :=
      convolution_assoc (μ := volume) (ν := volume) M M M M
        (fun x y z => mul_assoc x y z)
        halfTest_integrable.aestronglyMeasurable
        box_measurable.aestronglyMeasurable box_measurable.aestronglyMeasurable hfg hgk hnorm
    _ = _ := by rw [box_sq]

theorem lineTest_eq_four_boxes :
    lineTest = ((box ⋆[M, volume] box) ⋆[M, volume] box) ⋆[M, volume] box := by
  rw [box_sq, lineTest_eq_convolution]
  exact funext fun s => (assoc_boxes s).symm

theorem lineTest_contDiff : ContDiff ℝ 2 lineTest := by
  rw [lineTest_eq_four_boxes, box_sq]
  have h0 : ContDiff ℝ (0 : ℕ∞ω) halfTest := contDiff_zero.mpr halfTest_continuous
  have h1 : ContDiff ℝ (1 : ℕ∞ω) (halfTest ⋆[M, volume] box) :=
    contDiff_convolve_box (n := 0) h0
  exact contDiff_convolve_box (n := 1) h1

end Bolza.SpectralTrace.ConvolutionLineTestSmooth
