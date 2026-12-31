/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.Gap.GroundStateAlgebra
import Bolza.KYBall.Reference

/-!
The weak ground-state identity on an octagon uses actual native weak
gradients and the restriction of the native volume. The test is the H¹
representative of `u²/p`, and its product gradient is a separate input.
This is the integration step before the side-boundary Green identity in
the KY lemma on means.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Bolza.KYBall.Gap.GroundStateWeak

open Bundle GluedCurve MeasureTheory
open scoped ContDiff ENNReal InnerProductSpace Manifold UpperHalfPlane

attribute [local instance] T3AxialBaseline.sourcePseudoMetric
  T3AxialBaseline.sourceCharts T3AxialBaseline.sourceManifold

variable (G : WPNativeBolzaEvaluation.Geometry)
  (A : ThinPartAmbientL2.Cover G.group G.disjoint)

local notation "gR" => LocalMaximalityModelMetric.bundle (gC := G.metric)
local notation "HG" => LocalMaximalityCurveDensityRegularity.cover_isometry
  G.metric G.projection G.localDiffeo G.pullback
local notation "P" => 𝓘(ℝ, ThinPartFermi.Plane)
local notation "H" => Reference.H1 G A
local notation "val" => Reference.value G A
local notation "μ" => (BolzaSpectralInput.nativeVolume G : Measure Space)

/-- The selected full-H¹ weak gradient, in the native tangent coordinates. -/
abbrev gradient (u : H) : Space → ThinPartFermi.Plane := by
  letI := gR
  exact ThinPartSourceH1.gradient G.group G.disjoint G.projection G.quotient
    G.projection_eq G.localDiffeo HG A u

local notation "∇" => gradient G A

/-- The actual metric pairing of two native H¹ gradients. -/
def pairing (u w : H) (y : Space) : ℝ := by
  letI := gR
  exact @inner ℝ (TangentSpace P y) _ (∇ u y) (∇ w y)

/-- The nonnegative square in the weak ground-state calculation. -/
def remainder (u h : H) (y : Space) : ℝ := by
  letI := gR
  exact @norm (TangentSpace P y) _
    (∇ u y - (val u y / val h y) • ∇ h y) ^ 2

theorem remainder_nonneg (u h : H) (y : Space) : 0 ≤ remainder G A u h y := by
  unfold remainder
  exact sq_nonneg _

private theorem pairing_integrable (u w : H) :
    Integrable (pairing G A u w) μ := by
  letI := gR
  exact ThinPartSourceOperator.pairing_integrable G.group G.disjoint G.projection
    G.quotient G.projection_eq G.localDiffeo HG A u w

private theorem pointwise (u h t : H) (y : Space)
    (ht : ∇ t y = (2 * (val u y / val h y)) • ∇ u y -
      (val u y / val h y) ^ 2 • ∇ h y) :
    pairing G A u u y - pairing G A h t y = remainder G A u h y := by
  letI := gR
  change @inner ℝ (TangentSpace P y) _ (∇ u y) (∇ u y) -
    @inner ℝ (TangentSpace P y) _ (∇ h y) (∇ t y) = _
  rw [ht]
  exact GroundStateAlgebra.pointwise (V := TangentSpace P y)
    (∇ u y) (∇ h y) (val u y / val h y)

/-- Integration of the pointwise transform using the exact weak product
gradient. Integrability of the square follows from that identity. -/
theorem energy_sub_pairing (Ω : Set Space) (u h t : H)
    (ht : ∀ᵐ y ∂(Measure.restrict μ Ω), ∇ t y = (2 * (val u y / val h y)) • ∇ u y -
      (val u y / val h y) ^ 2 • ∇ h y) :
    (∫ y in Ω, pairing G A u u y ∂μ) - (∫ y in Ω, pairing G A h t y ∂μ) =
      ∫ y in Ω, remainder G A u h y ∂μ := by
  have hAE : (fun y => pairing G A u u y - pairing G A h t y) =ᵐ[Measure.restrict μ Ω]
      remainder G A u h := ht.mono fun y hy => pointwise G A u h t y hy
  calc
    _ = ∫ y in Ω, (pairing G A u u y - pairing G A h t y) ∂μ :=
      (integral_sub (pairing_integrable G A u u).integrableOn
        (pairing_integrable G A h t).integrableOn).symm
    _ = _ := integral_congr_ae hAE

end Bolza.KYBall.Gap.GroundStateWeak
