/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.Ac0060KyNineIntegrands.Native
import Bolza.KYBall.SignedAlphaMarkedDiskMetric

/-! The native graph coefficient with the phase retained for the signed terms. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.KYBall.KYNativeZSignedGraphField

open Complex Filter Topology GluedCurve CurveAtlas Set
open scoped ComplexConjugate UpperHalfPlane
open Bolza.Ac0060KyNineIntegrands.Native (rawScale)
open WPNativeBolzaEvaluation (Geometry)
open R2EOctagonBelyiSide.NormalizedMap (Normalization octagonQuotient)
open R2FMetricTransport.Base (BiholomorphicComparison)
open NativeMarkedDiskCoframe (diskMap)
open HarmonicCoordinates (numerator chartSign)
open KYFrobeniusClosedField (closedEta closedEta_eq_derivative_readout)
open KYInverseSchwarzRows (squareInverse)
open KleinDiskCoframeTransport (phase graph_beltrami)

set_option maxHeartbeats 1000000 in
/-- The signed Euler coefficient and the native graph coefficient differ by
the same inverse-square phase used in the coframe gradient transport. -/
theorem graph_coefficient (G : Geometry) {N : Normalization}
    (F : BiholomorphicComparison (octagonQuotient N)) (e : ℍ ≃ᵢ ℍ)
    (a : Affine) (ha : a.val.2 ≠ 0) {c : ℝ} (hc : 0 < c) {ζ z m : ℂ}
    (hζ : ‖ζ‖ < 1) (hz : z ≠ 0) (hW : (z ^ 4).re < 1)
    (hp : diskMap G F e ζ ∈ (chart false (.graph a ha)).source)
    (hAt : (chart false (.graph a ha) : Space → ℂ) (diskMap G F e ζ) = z)
    (hm : HasDerivAt ((chart false (.graph a ha) : Space → ℂ) ∘ diskMap G F e) m ζ)
    (hGerm : squareInverse c ∘ ((chart false (.graph a ha) : Space → ℂ) ∘ diskMap G F e)
      =ᶠ[𝓝 ζ] fun u : ℂ => u ^ 2) (i : Fin 3) :
    (rawScale G c : ℂ) *
      WPNativeBeltramiField.coefficients (HarmonicBasis.mu G i).val false (.graph a ha)
        ⟨diskMap G F e ζ, hp⟩ = closedEta ζ z i * conj (phase m) ^ 2 := by
  let k : Kind := .graph a ha
  let p : FrameRegularity.Patch false k := ⟨diskMap G F e ζ, hp⟩
  let ρ := G.rho false k p
  let s := (1 - ‖ζ‖ ^ 2) / 2
  let q : ℂ := numerator i z / ((c : ℂ) * (z ^ 5 - z))
  have hZ : z ∈ parameters k := by
    have hImage := (chart false k).map_source hp
    rw [chart_target false k] at hImage
    exact hAt ▸ hImage
  have hAlpha : QuadraticDifferential.alpha k z ^ 2 = 1 / (z ^ 5 - z) := by
    simpa [k, QuadraticDifferential.coefficient, QuadraticDifferential.weight] using
      (T3QuadraticDictionary.monomial_graph 0 a ha z hZ)
  have hX : QuadraticDifferential.X k z = z := rfl
  have hMetric : ρ * normSq m * s ^ 2 = 1 :=
    SignedAlphaMarkedDiskMetric.chart_metric_factor G F e hζ false k hp hm
  have hm₀ : m ≠ 0 := by
    intro he
    simp [he] at hMetric
  have hS : 0 < HarmonicBasis.scale G := inv_pos.mpr (T3NativeWPUnits.scale_pos G)
  have hRho : 0 < ρ := G.positive false k p
  have hBase : 1 - z ^ 4 ≠ 0 := by
    apply Complex.ne_zero_of_re_pos
    simpa only [sub_re, one_re] using sub_pos.mpr hW
  have hZden : z ^ 5 - z ≠ 0 := by
    rw [show z ^ 5 - z = -(z * (1 - z ^ 4)) by ring]
    exact neg_ne_zero.mpr (mul_ne_zero hz hBase)
  have hLocal : (s : ℂ) ^ 2 * conj (m ^ 2 * q) = closedEta ζ z i := by
    let g := (chart false k : Space → ℂ) ∘ diskMap G F e
    have hg : g ζ = z := hAt
    have hgz : g ζ ≠ 0 := hg.symm ▸ hz
    have hgw : (g ζ ^ 4).re < 1 := by rw [hg]; exact hW
    have h := closedEta_eq_derivative_readout hc.ne' hgz hm.differentiableAt hgw hGerm i
    rw [hm.deriv, hg] at h
    have hs : (s : ℂ) ^ 2 = (((1 - ‖ζ‖ ^ 2 : ℝ) : ℂ) ^ 2) / 4 := by
      unfold s
      push_cast
      ring
    rw [← h, hs]
    simp only [q, map_mul, map_div₀, map_pow, map_ofNat, div_eq_mul_inv, mul_inv_rev, map_inv₀]
    ring
  change (rawScale G c : ℂ) *
    WPNativeBeltramiField.coefficients (HarmonicBasis.mu G i).val false k p = _
  calc
    _ = conj q / (ρ : ℂ) := by
      rw [HarmonicChart.mu_in_chart, HarmonicChart.chartFactor]
      change _ * ((HarmonicBasis.scale G : ℂ) *
        conj (QuadraticDifferential.alpha k ((chart false k : Space → ℂ) (diskMap G F e ζ)) ^ 2) /
          (ρ : ℂ) * (chartSign false i : ℂ) *
          conj (numerator i (QuadraticDifferential.X k ((chart false k : Space → ℂ) (diskMap G F e ζ))))) = _
      rw [hAt, hAlpha, hX]
      simp only [chartSign, Bool.false_eq_true, ite_false, ofReal_one, mul_one, rawScale, ofReal_inv,
        ofReal_mul, q, map_div₀, map_mul, map_one, conj_ofReal]
      have hc' : (c : ℂ) ≠ 0 := ofReal_ne_zero.mpr hc.ne'
      have hS' : (HarmonicBasis.scale G : ℂ) ≠ 0 := ofReal_ne_zero.mpr hS.ne'
      have hRho' : (ρ : ℂ) ≠ 0 := ofReal_ne_zero.mpr hRho.ne'
      have hZ' : conj (z ^ 5 - z) ≠ 0 := (map_ne_zero _).mpr hZden
      field_simp [hc', hS', hRho', hZ'] <;> ring
    _ = _ := by rw [graph_beltrami ρ s m q hRho hm₀ hMetric, hLocal]

end Bolza.KYBall.KYNativeZSignedGraphField

#print axioms Bolza.KYBall.KYNativeZSignedGraphField.graph_coefficient
