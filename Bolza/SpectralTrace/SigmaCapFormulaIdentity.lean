/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.SpectralTrace.ConvolutionLineTestInverse
import Bolza.SpectralTrace.EllipticOrbitalIdentity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Normalize the identity contribution to the sigma cap. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.SpectralTrace.SigmaCapFormulaIdentity

open MeasureTheory Set
open ConvolutionLineTest (lineTest lineTest_even)
open ConvolutionLineTestSmooth (lineTest_contDiff)
open ConvolutionLineTestInverse (k₂_eq_distanceProfile)
open SigmaCapClassesProfile (k₂)

theorem identity_term :
    3 * k₂ 0 * ((Real.pi / 12 : ℝ) : ℂ) =
      ((-(1 / 8) * (∫ x in Ioi (0 : ℝ), deriv lineTest x / Real.sinh (x / 2)) : ℝ) : ℂ) := by
  rw [k₂_eq_distanceProfile, EllipticOrbitalIdentity.identity_value lineTest_even lineTest_contDiff]
  have hthree : ((3 : ℝ) : ℂ) = 3 := by norm_num
  rw [← hthree, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
  congr 1
  field_simp [Real.pi_ne_zero] <;> ring

end Bolza.SpectralTrace.SigmaCapFormulaIdentity
