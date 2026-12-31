/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.Reference
import Bolza.NativeRotationSector

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Bolza.KYBall.MarkedGap

open MeasureTheory
open scoped InnerProductSpace

/-- The mean of a function of the rotation sector is zero. -/
theorem mean_zero (G : WPNativeBolzaEvaluation.Geometry) (A : ThinPartAmbientL2.Cover G.group G.disjoint) (u : Reference.H1 G A)
    (hu : u ∈ NativeRotationSector.rhoSector G A) : ∫ p, Reference.value G A u p ∂BolzaSpectralInput.nativeVolume G = 0 := by
  rw [← NativeRotationSector.sector_mean_zero G A u hu]
  change _ = ⟪Reference.value G A (Reference.one G A), Reference.value G A u⟫_ℝ
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Reference.one_ae G A] with p hp
  rw [hp]
  simp

end Bolza.KYBall.MarkedGap
