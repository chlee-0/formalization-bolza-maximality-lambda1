/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.Reference
import Bolza.ThinPartCayleySchwarz

/-! The native scalar regularity transfers to the literal upper-half-plane
coordinates at the same differentiability order. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.KYBall.NativeUpperSmooth

open GluedCurve
open scoped ContDiff Manifold UpperHalfPlane
open WPNativeBolzaEvaluation (Geometry)

local notation "CR" => 𝓘(ℝ, ℂ)
local notation "CC" => 𝓘(ℂ, ℂ)
local notation "IR" => 𝓘(ℝ, ℝ)
local notation "P" => 𝓘(ℝ, ThinPartFermi.Plane)

attribute [local instance] T3AxialBaseline.sourcePseudoMetric
  T3AxialBaseline.sourceCharts T3AxialBaseline.sourceManifold

theorem contDiffOn_of_contMDiff (G : Geometry) {n : ℕ∞ω} {t : Space → ℝ}
    (ht : ContMDiff P IR n t) :
    ContDiffOn ℝ n (t ∘ G.projection ∘ UpperHalfPlane.ofComplex)
      UpperHalfPlane.upperHalfPlaneSet := by
  intro w hw
  have hoC : ContMDiffAt CC CC ω UpperHalfPlane.ofComplex w :=
    UpperHalfPlane.contMDiffAt_ofComplex hw
  have hoR : ContMDiffAt CR CR ω UpperHalfPlane.ofComplex w := by
    rw [← contMDiffWithinAt_univ] at hoC ⊢
    have ho := contMDiffWithinAt_iff.mp hoC
    exact contMDiffWithinAt_iff.mpr ⟨ho.1, ho.2.restrict_scalars ℝ⟩
  have hp : ContMDiffAt CR P n G.projection (UpperHalfPlane.ofComplex w) :=
    (G.localDiffeo (UpperHalfPlane.ofComplex w)).contMDiffAt.of_le (by simp)
  have htG : ContMDiffAt CR IR n (t ∘ G.projection) (UpperHalfPlane.ofComplex w) :=
    ht.contMDiffAt.comp _ hp
  have htC : ContMDiffAt CR IR n (t ∘ G.projection ∘ UpperHalfPlane.ofComplex) w :=
    htG.comp w (hoR.of_le (by simp))
  exact (contMDiffAt_iff_contDiffAt.mp htC).contDiffWithinAt

theorem contDiffOn (G : Geometry) {t : Space → ℝ} (ht : Reference.Smooth t) :
    ContDiffOn ℝ ∞ (t ∘ G.projection ∘ UpperHalfPlane.ofComplex)
      UpperHalfPlane.upperHalfPlaneSet :=
  contDiffOn_of_contMDiff G (ThinPartRealModel.scalar_smooth t ht)

end Bolza.KYBall.NativeUpperSmooth

#print axioms Bolza.KYBall.NativeUpperSmooth.contDiffOn_of_contMDiff
#print axioms Bolza.KYBall.NativeUpperSmooth.contDiffOn
