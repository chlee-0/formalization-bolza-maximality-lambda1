/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.R2TriangleMap.HorizontalSeam
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.Ring

/-! Holomorphic changes of coordinates for the straight and circular edges. -/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace Bolza.R2TriangleMap.SeamFlattening

open Complex Filter Set Topology
open Bolza.R2TriangleMap.HorizontalSeam (differentiableOn_across_horizontal)

private theorem differentiableAt_of_flattening {F φ ψ : ℂ → ℂ} {z : ℂ} {t : ℝ}
    {seam : ℂ → Prop}
    (hlocal : ∀ᶠ v in 𝓝 z, ContinuousAt F v ∧ (¬ seam v → DifferentiableAt ℂ F v))
    (hφ : DifferentiableAt ℂ φ z) (hψ : ψ (φ z) = z)
    (hleft : ψ ∘ φ =ᶠ[𝓝 z] id)
    (hback : ∀ᶠ w in 𝓝 (φ z), DifferentiableAt ℂ ψ w ∧ (seam (ψ w) → w.im = t)) :
    DifferentiableAt ℂ F z := by
  have ht : Tendsto ψ (𝓝 (φ z)) (𝓝 z) := by
    have hc := hback.self_of_nhds.1.continuousAt
    change Tendsto ψ (𝓝 (φ z)) (𝓝 (ψ (φ z))) at hc
    rwa [hψ] at hc
  have hlift := ht.eventually hlocal
  obtain ⟨U, hsub, hU, hzU⟩ := mem_nhds_iff.mp (hlift.and hback)
  have hc : ContinuousOn (F ∘ ψ) U := by
    intro w hw
    obtain ⟨⟨hc, _⟩, hd, _⟩ := hsub hw
    exact (hc.comp hd.continuousAt).continuousWithinAt
  have hd : ∀ w ∈ U, w.im ≠ t → DifferentiableAt ℂ (F ∘ ψ) w := by
    intro w hw hne
    obtain ⟨⟨_, hf⟩, hd, hs⟩ := hsub hw
    exact (hf (fun h => hne (hs h))).comp w hd
  have hF := (differentiableOn_across_horizontal hU hc hd _ hzU).differentiableAt (hU.mem_nhds hzU)
  apply (hF.comp z hφ).congr_of_eventuallyEq
  exact hleft.mono fun w hw => congrArg F hw.symm

theorem differentiableAt_across_vertical {F : ℂ → ℂ} {z : ℂ}
    (hlocal : ∀ᶠ w in 𝓝 z, ContinuousAt F w ∧ (w.re ≠ 0 → DifferentiableAt ℂ F w)) :
    DifferentiableAt ℂ F z := by
  have hI : I * I = -1 := by simpa only [pow_two] using I_sq
  have hleft (w : ℂ) : -(I * (I * w)) = w := by rw [← mul_assoc, hI, neg_one_mul, neg_neg]
  refine differentiableAt_of_flattening (seam := fun w => w.re = 0) (t := 0) hlocal
    (φ := fun w => I * w) (ψ := fun w => -(I * w))
    (differentiableAt_id.const_mul I) (hleft z)
    (Eventually.of_forall hleft) (Eventually.of_forall fun w => ⟨?_, ?_⟩)
  · exact (differentiableAt_id.const_mul I).neg
  · intro hw
    simpa only [neg_re, mul_re, I_re, I_im, zero_mul, one_mul, zero_sub, neg_neg] using hw

private def circleCoord (l : ℝ) (z : ℂ) : ℂ := I / (z - (l : ℂ))

private def circleCoordInv (l : ℝ) (w : ℂ) : ℂ := (l : ℂ) + I / w

private theorem I_div_I_div (x : ℂ) : I / (I / x) = x := by
  rw [div_div_eq_mul_div, mul_comm I x, mul_div_cancel_right₀ _ I_ne_zero]

private theorem circleCoord_left (l : ℝ) (z : ℂ) :
    circleCoordInv l (circleCoord l z) = z := by
  rw [circleCoordInv, circleCoord, I_div_I_div]
  ring

private theorem circleCoord_right (l : ℝ) (w : ℂ) :
    circleCoord l (circleCoordInv l w) = w := by
  have h : (l : ℂ) + I / w - (l : ℂ) = I / w := by ring
  rw [circleCoord, circleCoordInv, h, I_div_I_div]

private theorem circleCoord_im {l R : ℝ} {z : ℂ} (hz : z ≠ (l : ℂ)) (hR : R ≠ 0)
    (hs : normSq (z - (l : ℂ)) = (2 * R) * (z.re - l)) :
    (circleCoord l z).im = 1 / (2 * R) := by
  rw [circleCoord, div_im]
  simp only [I_im, I_re, one_mul, zero_mul, zero_div, sub_zero, sub_re, ofReal_re]
  apply (div_eq_div_iff (Complex.normSq_pos.mpr (sub_ne_zero.mpr hz)).ne'
    (mul_ne_zero two_ne_zero hR)).mpr
  rw [hs, one_mul, mul_comm]

/-- Inversion about a real endpoint sends a circle to a horizontal line. -/
theorem differentiableAt_across_circle {F : ℂ → ℂ} {z : ℂ} {l R : ℝ}
    (hz : z ≠ (l : ℂ)) (hR : R ≠ 0)
    (hlocal : ∀ᶠ w in 𝓝 z, ContinuousAt F w ∧
      (normSq (w - (l : ℂ)) ≠ (2 * R) * (w.re - l) → DifferentiableAt ℂ F w)) :
    DifferentiableAt ℂ F z := by
  have hφ : DifferentiableAt ℂ (circleCoord l) z :=
    (differentiableAt_const I).div (differentiableAt_id.sub_const (l : ℂ)) (sub_ne_zero.mpr hz)
  have hφne : circleCoord l z ≠ 0 := div_ne_zero I_ne_zero (sub_ne_zero.mpr hz)
  refine differentiableAt_of_flattening (t := 1 / (2 * R))
    (seam := fun w => normSq (w - (l : ℂ)) = (2 * R) * (w.re - l))
    hlocal hφ (circleCoord_left l z)
    (Eventually.of_forall (circleCoord_left l)) ?_
  filter_upwards [eventually_ne_nhds hφne] with w hwn
  refine ⟨(differentiableAt_const (l : ℂ)).add
    ((differentiableAt_const I).div differentiableAt_id hwn), ?_⟩
  intro hs
  have hi : circleCoordInv l w ≠ (l : ℂ) := by
    intro he
    have hz' : I / w = 0 := by
      change (l : ℂ) + I / w = (l : ℂ) at he
      exact add_left_cancel (he.trans (add_zero _).symm)
    exact (div_ne_zero I_ne_zero hwn) hz'
  simpa only [circleCoord_right] using circleCoord_im hi hR hs

end Bolza.R2TriangleMap.SeamFlattening
