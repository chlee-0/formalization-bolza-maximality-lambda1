/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.Ac0060KyNineIntegrands.Native
import Bolza.KYBall.KYNativeZTotalQuadrature
import Bolza.KYBall.KYNativeZN2CertifiedQuadrature
import Bolza.KYBall.SignedAlphaGlobalCap
import Bolza.NativeConeLiftComparison
import Bolza.KYBall.AreaResponseMemberData
import Bolza.KYBall.HarmonicWP

/-! Native integration of the field norm row with the 48 chamber labels and
the two sheets. The underlying norm is that of the same marked harmonic basis. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.KYBall.KYNativeZN2Integral

open GluedCurve MeasureTheory Set WPNativeBolzaEvaluation
open scoped UpperHalfPlane
open R2EOctagonBelyiSide.NormalizedMap (Normalization octagonQuotient)
open R2FMetricTransport.Base (BiholomorphicComparison)
open Bolza.Ac0060KyNineIntegrands (n2)
open Bolza.Ac0060KyNineIntegrands.Native (n2_pullback rawScale)
open ThinPartCoordinateChambers (Label motion)
open KYNativeZIntegral (MarkedInverseOnSquare)
open ThinPartVertexGaussTensor (tensorIntegral tensorRule)
open ThinPartVertexLegendreRoots (nodes)
open ThinPartVertexLegendreQuadrature (weight)

attribute [local instance] T3AxialBaseline.sourcePseudoMetric
  T3AxialBaseline.sourceCharts T3AxialBaseline.sourceManifold

local notation "crd" => SphereGeneratorAction.coordinates
local notation "deck" => NativeChamberSheetBudgets.hyperellipticDiffeo
local notation "μ[" G "]" => BolzaSpectralInput.nativeVolume G
local notation "Plane" => ThinPartFermi.Plane

/-- The native integrand before the 96-copy chamber reduction. -/
def rawDensity (G : Geometry) (c : ℝ) (p : Space) : ℝ :=
  rawScale G c ^ 2 * Inputs.S G p / 3

set_option maxHeartbeats 800000 in
private theorem field_square_integrable (G : Geometry) (hS : S_B) (i : Fin 3) :
    Integrable (fun p => ‖Inputs.mu G i p‖ ^ 2) μ[G] := by
  let H := Inputs.muField G i
  exact WPHarmonicBoundedness.automatic_square_integrable MeasurableFrame.canonicalCover G.rho
    G.compatible G.positive G.metric G.assembled G.group G.disjoint
    G.analytic G.projection G.quotient G.projection_eq G.localDiffeo G.pullback
    systole systole_pos (c1_systole_lower hS G) G.measurable
    (WPNativeBeltramiField.coefficients H.val)
    (WPNativeBeltramiField.compatible H.val H.property.1) H.property.2

theorem rawDensity_integrable (G : Geometry) (hS : S_B) (c : ℝ) :
    Integrable (rawDensity G c) μ[G] := by
  have hSum : Integrable (Inputs.S G) μ[G] :=
    integrable_finsetSum _ (fun i _ => field_square_integrable G hS i)
  change Integrable (fun p : Space => rawScale G c ^ 2 * Inputs.S G p / 3) μ[G]
  exact (hSum.const_mul (rawScale G c ^ 2)).div_const 3

/-- The raw field norm is the square of the common unnormalized field scale. -/
theorem integral_rawDensity_eq_scale_sq (G : Geometry) (hS : S_B) (c : ℝ) :
    (∫ p, rawDensity G c p ∂μ[G]) = rawScale G c ^ 2 := by
  have hUnit (i : Fin 3) : (∫ p, ‖Inputs.mu G i p‖ ^ 2 ∂μ[G]) = 1 := by
    rw [AreaResponseMemberData.volume_eq_atlas G, Inputs.mu_eq_nativeMu]
    have h := HarmonicWP.normalized_wpNormSq G i
    rw [HarmonicBasis.mu, T3QuadraticDictionary.wpNormSq] at h
    exact h
  have hTotal : (∫ p, Inputs.S G p ∂μ[G]) = 3 := by
    change (∫ p, ∑ i : Fin 3, ‖Inputs.mu G i p‖ ^ 2 ∂μ[G]) = _
    rw [integral_finsetSum Finset.univ (fun i _ => field_square_integrable G hS i)]
    simp only [hUnit, Fin.sum_univ_three] <;> norm_num
  simp only [rawDensity, integral_div, integral_const_mul, hTotal]
  ring

/-- The volume-preserving chamber lift and the one used for field covariance
can differ by the sheet swap. The field norm has the same value on both lifts. -/
theorem rawDensity_label (G : Geometry) (c : ℝ) (a : Label) :
    ∃ D : Space ≃ₜ Space, (∀ p, crd (D p) = motion a (crd p)) ∧
      MeasurePreserving (D : Space → Space) μ[G] μ[G] ∧
      ∀ p, rawDensity G c (D p) = rawDensity G c p := by
  obtain ⟨D, hD, hPres⟩ := NativeChamberLabels.realized G a
  obtain ⟨E, hE, hInv⟩ := SignedAlphaGlobalCap.S_label G a
  refine ⟨D, hD, hPres, fun p => ?_⟩
  have hCoord : crd (D p) = crd (E p) := (hD p).trans (hE p).symm
  have hS : Inputs.S G (D p) = Inputs.S G p := by
    rcases NativeConeLiftComparison.coordinate_fiber (E p) (D p) hCoord with h | h
    · exact (congrArg (Inputs.S G) h).trans (hInv p)
    · rw [h, ← NativeChamberSheetBudgets.hyperellipticDiffeo_apply]
      exact (SignedAlphaGlobalCap.S_deck G (E p)).trans (hInv p)
  rw [rawDensity, rawDensity, hS]

theorem native_integral (G : Geometry) (hS : S_B) {N : Normalization}
    (F : BiholomorphicComparison (octagonQuotient N)) (e : ℍ ≃ᵢ ℍ) {c : ℝ}
    (hc : 3 ≤ c) (hGerm : MarkedInverseOnSquare G F e c) :
    (∫ p, rawDensity G c p ∂μ[G]) = tensorIntegral (fun p : Plane => n2 c p.1 p.2) 0 1 0 1 := by
  have hc₀ : 0 < c := (by norm_num : (0 : ℝ) < 3).trans_le hc
  refine KYNativeZTotalQuadrature.total_integral G F e hc₀ hGerm (rawDensity G c)
    (rawDensity_integrable G hS c) ?_ ?_ _ ?_ (KYNativeZN2Quadrature.continuousOn_n2 hc)
  · intro p _
    simp only [rawDensity, SignedAlphaGlobalCap.S_deck]
  · intro a
    obtain ⟨D, hD, hPres, hInv⟩ := rawDensity_label G c a
    exact ⟨D, hD, hPres, fun p _ => hInv p⟩
  · intro p hp
    exact (n2_pullback G F e hc₀ hGerm hp.1 hp.2).symm


/-- The field budget on the supplied marked chart, with the finite sum enclosed
at the precision used by the source certificate. -/
theorem native_tolerance (G : Geometry) (hS : S_B) {N : Normalization}
    (F : BiholomorphicComparison (octagonQuotient N)) (e : ℍ ≃ᵢ ℍ) {c : ℝ}
    (hc : c ∈ Icc (3125365948503 / 10^12 : ℝ) (3125365953051 / 10^12))
    (hGerm : MarkedInverseOnSquare G F e c)
    (hSum : |tensorRule (fun p : Plane => n2 c p.1 p.2) 0 1 0 1 23 11
      (nodes 23) (weight 23 (nodes 23)) (nodes 11) (weight 11 (nodes 11)) - 7.006593| ≤ 1 / 20000) :
    |(∫ p, rawDensity G c p ∂μ[G]) - 7.006593| ≤ 0.0000500165 := by
  have hc₀ : 3 ≤ c := (by norm_num : (3 : ℝ) ≤ 3125365948503 / 10^12).trans hc.1
  rw [native_integral G hS F e hc₀ hGerm]
  refine KYNativeZRuleBudget.raw_deviation (KYNativeZN2CertifiedQuadrature.tensor_error hc) hSum ?_
  exact KYNativeZRuleBudget.rule_budgets.2.2.1

end Bolza.KYBall.KYNativeZN2Integral

#print axioms Bolza.KYBall.KYNativeZN2Integral.rawDensity_integrable
#print axioms Bolza.KYBall.KYNativeZN2Integral.rawDensity_label
#print axioms Bolza.KYBall.KYNativeZN2Integral.native_integral
#print axioms Bolza.KYBall.KYNativeZN2Integral.native_tolerance
#print axioms Bolza.KYBall.KYNativeZN2Integral.integral_rawDensity_eq_scale_sq
