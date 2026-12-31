/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Squared norm of a chosen representative of an L² class. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.SpectralTrace.SigmaModeRowsL2

open MeasureTheory
open scoped InnerProductSpace

set_option profiler true in
theorem norm_sq_eq_integral_of_ae {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {μ : Measure X} (v : Lp E 2 μ) (f : X → E)
    (hf : (v : X → E) =ᵐ[μ] f) : ‖v‖ ^ 2 = ∫ a, ‖f a‖ ^ 2 ∂μ := by
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  calc
    _ = inner ℂ v v := by
      rw [Complex.ofReal_pow]
      exact (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) v).symm
    _ = ∫ a, inner ℂ (v a) (v a) ∂μ := L2.inner_def v v
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [hf] with a ha
      rw [ha, Complex.ofReal_pow]
      exact inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (f a)

end Bolza.SpectralTrace.SigmaModeRowsL2
