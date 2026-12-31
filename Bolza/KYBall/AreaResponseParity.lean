/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.AreaResponseVarianceParts
import Bolza.NativeMixedCancellation

noncomputable section

namespace Bolza.KYBall.AreaResponseParity

open GluedCurve MeasureTheory WPNativeBolzaEvaluation
open AreaResponseVarianceParts AreaResponseVariancePointwise

private theorem combine_neg (z : Fin 3 → ℂ) (x : Fin 3 → ℝ) :
    combine z (-x) = -combine z x := by
  simp only [combine, Pi.neg_apply, Complex.ofReal_neg, neg_mul, Finset.sum_neg_distrib]

private theorem norm_parity (u v : ℂ) :
    ‖-u + Complex.I * v‖ ^ 2 + ‖u + Complex.I * v‖ ^ 2 =
      2 * (‖u‖ ^ 2 + ‖v‖ ^ 2) := by
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
    Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.neg_re,
    Complex.neg_im, Complex.I_re, Complex.I_im]
  ring

/-- The known antipodal change swaps the real coordinate block
and preserves the native measure, so the mixed integral is zero. -/
theorem mixed_zero_of_upstream (G : Geometry) (A : ThinPartAmbientL2.Cover G.group G.disjoint)
    (x y : Fin 3 → ℝ)
    (hν : ∀ x y : Fin 3 → ℝ, ∀ᵐ p ∂BolzaSpectralInput.nativeVolume G,
      T3NativeFullEnergy.nativeMu G x y p =
        combine (fun i => Inputs.mu G i p) x + Complex.I * combine (fun i => Inputs.mu G i p) y) :
    (∫ p, evenPart G x y p * oddPart G x y p ∂BolzaSpectralInput.nativeVolume G) = 0 := by
  obtain ⟨_, g, _, _, _, _, _, _, hX, hY⟩ := AntipodalChange.antipodal_change G A
  have hx := NativeMixedCancellation.nativeMu_norm_swap G g hX hY x 0
  have hy := NativeMixedCancellation.nativeMu_norm_swap G g hX hY y 0
  have hxy := NativeMixedCancellation.nativeMu_norm_swap G g hX hY x y
  have he : (fun p => evenPart G x y (g.map p)) =ᵐ[BolzaSpectralInput.nativeVolume G]
      evenPart G x y := by
    filter_upwards [hx, hy, hν (-x) 0, hν x 0, hν (-y) 0, hν y 0]
      with p hxp hyp hxn hx0 hyn hy0
    have hzero : combine (fun i => Inputs.mu G i p) 0 = 0 := by simp [combine]
    unfold evenPart Surface.w
    rw [hxp, hyp, hxn, hx0, hyn, hy0]
    simp only [hzero, mul_zero, add_zero, combine_neg, norm_neg]
  have ho : (fun p => oddPart G x y (g.map p)) =ᵐ[BolzaSpectralInput.nativeVolume G]
      fun p => -oddPart G x y p := by
    filter_upwards [he, hxy, hν (-x) y, hν x y, hν x 0, hν y 0]
      with p hep hwp hnp hp hx0 hy0
    have hzero : combine (fun i => Inputs.mu G i p) 0 = 0 := by simp [combine]
    have hpar := norm_parity (combine (fun i => Inputs.mu G i p) x)
      (combine (fun i => Inputs.mu G i p) y)
    change ‖T3NativeFullEnergy.nativeMu G x y (g.map p)‖ ^ 2 - evenPart G x y (g.map p) =
      -(‖T3NativeFullEnergy.nativeMu G x y p‖ ^ 2 - evenPart G x y p)
    rw [hep, hwp, hnp, hp, combine_neg]
    unfold evenPart Surface.w
    simp only [hx0, hy0, hzero, mul_zero, add_zero]
    linarith only [hpar]
  exact NativeMixedCancellation.integral_weighted_odd g _ _ he ho

end Bolza.KYBall.AreaResponseParity
