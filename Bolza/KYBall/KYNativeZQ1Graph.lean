/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.KYNativeZSignedGraphField
import Bolza.ConeEnergyChartPhase
import Bolza.KYBall.Inputs

/-! The real Q1 contraction has the same value in the selected and marked graph frames. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Bolza.KYBall.KYNativeZQ1Graph

open Complex Filter GluedCurve CurveAtlas
open scoped ComplexConjugate ContDiff Manifold Topology UpperHalfPlane
open WPNativeBolzaEvaluation (Geometry)
open R2EOctagonBelyiSide.NormalizedMap (Normalization octagonQuotient)
open R2FMetricTransport.Base (BiholomorphicComparison)
open NativeMarkedDiskCoframe (diskMap)
open KYInverseSchwarzRows (squareInverse)
open KYFrobeniusClosedField (closedEta)
open Bolza.Ac0060KyNineIntegrands.Native (rawScale)
open LocalMaximalityCurveCoefficient (coefficient localCoefficient)

attribute [local instance] T3AxialBaseline.sourcePseudoMetric
  T3AxialBaseline.sourceCharts T3AxialBaseline.sourceManifold

local notation "P" => 𝓘(ℝ, ThinPartFermi.Plane)
local notation "IR" => 𝓘(ℝ, ℝ)
local notation "IC" => 𝓘(ℝ, ℂ)
local notation "Cv" => MeasurableFrame.canonicalCover

/-- A harmonic axis and two native covectors contract in any common chart. -/
theorem selected_product (G : Geometry) (i : Fin 3) (b : Bool) (k : Kind) (p : Space)
    (hp : p ∈ (chart b k).source) (V W : ∀ q : Space, TangentSpace IC q) :
    Inputs.mu G i p * coefficient Cv G.rho V p * coefficient Cv G.rho W p =
      WPNativeBeltramiField.coefficients (HarmonicBasis.mu G i).val b k ⟨p,hp⟩ *
        localCoefficient G.rho b k p hp (V p) * localCoefficient G.rho b k p hp (W p) := by
  let C := Cv
  let μ := WPNativeBeltramiField.coefficients (HarmonicBasis.mu G i).val
  have hμ : BeltramiEnergy.Compatible μ :=
    WPNativeBeltramiField.compatible _ (HarmonicBasis.mu G i).property.1
  obtain ⟨j,hj⟩ := C.mem_cell p
  let hOld := (C.cellLift j ⟨p,hj⟩).property
  let phase := FrameChange.phase (C.side j) b (C.kind j) k p
  change BeltramiEnergy.selected C μ p * coefficient C G.rho V p *
    coefficient C G.rho W p =
      μ b k ⟨p,hp⟩ * localCoefficient G.rho b k p hp (V p) * localCoefficient G.rho b k p hp (W p)
  rw [BeltramiEnergy.selected_of_mem C μ hj,
    LocalMaximalityCurveCoefficient.coefficient_of_mem C G.rho V hj,
    LocalMaximalityCurveCoefficient.coefficient_of_mem C G.rho W hj,
    hμ (C.side j) b (C.kind j) k p hOld hp,
    ConeEnergyChartPhase.local_covector_change G.rho G.compatible G.positive
      (C.side j) b (C.kind j) k p hOld hp (V p),
    ConeEnergyChartPhase.local_covector_change G.rho G.compatible G.positive
      (C.side j) b (C.kind j) k p hOld hp (W p)]
  let m := μ (C.side j) (C.kind j) (C.cellLift j ⟨p,hj⟩)
  let av := localCoefficient G.rho (C.side j) (C.kind j) p hOld (V p)
  let aw := localCoefficient G.rho (C.side j) (C.kind j) p hOld (W p)
  change m * av * aw = m * conj phase ^ 2 * (phase * av) * (phase * aw)
  rw [mul_comm phase av, mul_comm phase aw]
  exact (FormPullback.phase_variation phase m av aw (FrameChange.phase_unit _ _ _ _ p hOld hp)).symm

/-- Two classical native half-gradients give the real full-coframe
contraction with the closed Euler coefficient on the marked disk. -/
theorem disk_product (G : Geometry) {N : Normalization}
    (F : BiholomorphicComparison (octagonQuotient N)) (e : ℍ ≃ᵢ ℍ)
    (a : Affine) (ha : a.val.2 ≠ 0) {c : ℝ} (hc : 0 < c) {ζ z m : ℂ}
    (hζ : ‖ζ‖ < 1) (hz : z ≠ 0) (hW : (z ^ 4).re < 1)
    (hp : diskMap G F e ζ ∈ (chart false (.graph a ha)).source)
    (hAt : (chart false (.graph a ha) : Space → ℂ) (diskMap G F e ζ) = z)
    (hm : HasDerivAt ((chart false (.graph a ha) : Space → ℂ) ∘ diskMap G F e) m ζ)
    (hGerm : squareInverse c ∘ ((chart false (.graph a ha) : Space → ℂ) ∘ diskMap G F e)
      =ᶠ[𝓝 ζ] fun u : ℂ => u ^ 2) (i : Fin 3)
    (f g : Space → ℝ) (hf : ContMDiff P IR 1 f) (hg : ContMDiff P IR 1 g) :
    let y := diskMap G F e ζ
    let d := LocalMaximalityCurveH1Coefficient.raw Cv G.rho
    (rawScale G c : ℂ) * (Inputs.mu G i y * d (NativeTrialTestSupport.classicalGradient G f) y *
        d (NativeTrialTestSupport.classicalGradient G g) y) =
      closedEta ζ z i * (KleinDiskCoframe.fullCoframe (f ∘ diskMap G F e) ζ / 2) *
        (KleinDiskCoframe.fullCoframe (g ∘ diskMap G F e) ζ / 2) := by
  let y := diskMap G F e ζ
  let V (p : Space) := LocalMaximalityModelMetric.tangentEquiv p
    (NativeTrialTestSupport.classicalGradient G f p)
  let W (p : Space) := LocalMaximalityModelMetric.tangentEquiv p
    (NativeTrialTestSupport.classicalGradient G g p)
  let k : Kind := .graph a ha
  let ph := KleinDiskCoframeTransport.phase m
  let cf := KleinDiskCoframe.fullCoframe (f ∘ diskMap G F e) ζ / 2
  let cg := KleinDiskCoframe.fullCoframe (g ∘ diskMap G F e) ζ / 2
  have hMetric := SignedAlphaMarkedDiskMetric.chart_metric_factor G F e hζ false k hp hm
  have hm₀ : m ≠ 0 := by intro he; simp [he] at hMetric
  have hV : localCoefficient G.rho false k y hp (V y) = cf * ph :=
    SignedAlphaMarkedDiskMetric.c1_halfGradient G F e hζ false k hp hm f hf
  have hW' : localCoefficient G.rho false k y hp (W y) = cg * ph :=
    SignedAlphaMarkedDiskMetric.c1_halfGradient G F e hζ false k hp hm g hg
  have hField := KYNativeZSignedGraphField.graph_coefficient G F e a ha hc hζ hz hW hp hAt hm hGerm i
  change (rawScale G c : ℂ) * (Inputs.mu G i y * coefficient Cv G.rho V y *
      coefficient Cv G.rho W y) = _
  rw [selected_product G i false k y hp V W, hV, hW']
  simp only [← mul_assoc]
  rw [hField]
  simpa only [← mul_assoc] using FormPullback.phase_variation ph (closedEta ζ z i) cf cg (KleinDiskCoframeTransport.phase_unit hm₀)

end Bolza.KYBall.KYNativeZQ1Graph

#print axioms Bolza.KYBall.KYNativeZQ1Graph.selected_product
#print axioms Bolza.KYBall.KYNativeZQ1Graph.disk_product
