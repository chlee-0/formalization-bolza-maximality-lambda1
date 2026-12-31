/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.SpectralTrace.SigmaCapClassesProfile
import Bolza.SpectralTrace.AbelHalfTestContinuousWeight
import Bolza.SpectralTrace.ConvolutionLineTestTranslate

/-! Continuity of the convolution through the centre despite the singular half-profile. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.SpectralTrace.ConvolutionLineTestContinuous

open MeasureTheory
open scoped UpperHalfPlane MatrixGroups
open SigmaCapClassesProfile
open TheoryFirst.CompactConvolution (convolution)
open ConvolutionLineTestTranslate (translate continuous_integral_translate)

private theorem halfProfile_translate (w z : ℍ) :
    halfProfile (dist UpperHalfPlane.I (translate w z)) = halfProfile (dist z w) := by
  rw [translate, ← dist_smul w.toSL2R UpperHalfPlane.I (w.toSL2R⁻¹ • z),
    UpperHalfPlane.toSL2R_smul_I, smul_inv_smul, dist_comm]

theorem continuous_convolution :
    Continuous (convolution volume halfProfile UpperHalfPlane.I) := by
  let f : ℍ → ℂ := fun z => halfProfile (dist UpperHalfPlane.I z)
  have hf : MemLp f 2 volume := by
    simpa only [f, dist_comm] using AbelHalfTestUpperL2.memLp_at_I height_nonneg radius_pos
  have hfi : Integrable f := by
    simpa only [f, mul_one] using
      AbelHalfTestContinuousWeight.integrable_mul height_nonneg radius_pos UpperHalfPlane.I
        (f := fun _ => (1 : ℂ)) continuous_const
  have heq : (fun w : ℍ => ∫ z : ℍ, f z * f (translate w z)) =
      convolution volume halfProfile UpperHalfPlane.I := by
    funext w
    simp only [f, convolution, halfProfile_translate]
  rw [← heq]
  exact continuous_integral_translate hf hfi hf

end Bolza.SpectralTrace.ConvolutionLineTestContinuous
