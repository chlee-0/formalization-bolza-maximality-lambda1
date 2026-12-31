/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.KYNativeZChart

/-! The conformal area uses the radius of the forward disk coordinate.
Its value follows from the squared inverse law. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.KYBall.KYNativeZDiskRadius

open KYNativeZChart (branch disk disk_sq)
open KYInverseSchwarzRows (squareInverse)
open Filter Topology

theorem norm_eq_of_inverse_value {C q t : ℝ} (hC : 0 < C) {ζ : ℂ}
    (hvalue : squareInverse C (branch q t) = ζ ^ 2) :
    ‖disk C q t‖ = ‖ζ‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simpa only [norm_pow] using congrArg norm ((disk_sq C q t hC).trans hvalue)

/-- The marked inverse germ and its chart value supply the forward
radius at the marked point. -/
theorem norm_eq_of_inverse_germ {C q t : ℝ} (hC : 0 < C) {ζ : ℂ}
    {readout : ℂ → ℂ} (hat : readout ζ = branch q t)
    (hlocal : squareInverse C ∘ readout =ᶠ[𝓝 ζ] fun u : ℂ => u ^ 2) :
    ‖disk C q t‖ = ‖ζ‖ := by
  apply norm_eq_of_inverse_value hC
  have hv := hlocal.eq_of_nhds
  change squareInverse C (readout ζ) = ζ ^ 2 at hv
  rwa [hat] at hv

end Bolza.KYBall.KYNativeZDiskRadius

#print axioms Bolza.KYBall.KYNativeZDiskRadius.norm_eq_of_inverse_value
#print axioms Bolza.KYBall.KYNativeZDiskRadius.norm_eq_of_inverse_germ
