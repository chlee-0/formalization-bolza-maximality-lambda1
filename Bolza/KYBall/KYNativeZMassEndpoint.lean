/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.KYNativeZMassNative
import Bolza.KYBall.KYNativeZMassContinuity
import Bolza.KYBall.KYNativeZMassCheckedSum
import Bolza.KYBall.KYNativeZMassSliceCertified

/-! Attach the checked Gauss sum to the squared native trial component
once the two analytic slice bounds hold at the marked scale. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.KYBall.KYNativeZMassEndpoint

open GluedCurve MeasureTheory Set
open scoped UpperHalfPlane Manifold
open WPNativeBolzaEvaluation (Geometry)
open R2EOctagonBelyiSide.NormalizedMap (Normalization octagonQuotient)
open R2FMetricTransport.Base (BiholomorphicComparison)
open OctagonMarkedInterior (point)
open OctagonTriangleInteriors (reflectedRegion)
open NativeMarkedClosedChamber (CenterMark MidpointMark)
open NativeChamberFirstSheet (firstInclusion firstInclusion_openEmbedding)
open OctagonTrialColumns (column)
open OctagonTrialFold (extend)
open OctagonTriangleReadout (openSeed)
open KYNativeZMassSum (massIntegrand)
open KYNativeZQuadrature (Slice)

attribute [local instance] T3AxialBaseline.sourcePseudoMetric
  T3AxialBaseline.sourceCharts T3AxialBaseline.sourceManifold

local notation "sheet" =>
  ThinPartPromotedSheets.charts firstInclusion firstInclusion_openEmbedding 0

theorem component_mass_tolerance (G : Geometry) {N : Normalization}
    (F : BiholomorphicComparison (octagonQuotient N)) (e : ℍ ≃ᵢ ℍ)
    (H : reflectedRegion ≃ₜ (sheet).source)
    (hH : ∀ z : reflectedRegion, (H z : Space) = point G F (e z))
    (hc : CenterMark F) (hm : MidpointMark F)
    (he : e = 1 ∨ e = R2EOctagonBelyiSide.Action.rotation ^ 4)
    (Sq : ∀ C ∈ Icc (3125365948503 / 10^12 : ℝ) (3125365953051 / 10^12 : ℝ),
      ∀ t ∈ Icc (0 : ℝ) 1, Slice (fun q => massIntegrand C (q, t)) 2 3573)
    (St : ∀ C ∈ Icc (3125365948503 / 10^12 : ℝ) (3125365953051 / 10^12 : ℝ),
      ∀ q ∈ Icc (0 : ℝ) 1, Slice (fun t => massIntegrand C (q, t)) 3 352.5)
    (i : Fin 3) :
    |(∫ p, extend (openSeed H column) (SphereGeneratorAction.coordinates p) i ^ 2
      ∂BolzaSpectralInput.nativeVolume G) - 2.796507| ≤ 0.0000500272 := by
  obtain ⟨C, hC, hMass⟩ := KYNativeZMassNative.exists_component_integral G F e H hH hc hm he
    (fun _ h => KYNativeZMassContinuity.continuousOn_mass h)
  have hClo : 3 ≤ C := (by norm_num : (3 : ℝ) ≤ 3125365948503 / 10^12).trans hC.1
  apply KYNativeZMassSum.mass_tolerance _ (KYNativeZMassCheckedSum.exact_sum_enclosed hC)
  rw [hMass i]
  exact KYNativeZTotalQuadrature.gauss_23_11_at_three (massIntegrand C)
    (KYNativeZMassContinuity.continuousOn_mass hClo) (by norm_num) (by norm_num) (Sq C hC) (St C hC)

/-- The checked slices give the mass tolerance on the supplied native chart. -/
theorem component_mass_tolerance_certified (G : Geometry) {N : Normalization}
    (F : BiholomorphicComparison (octagonQuotient N)) (e : ℍ ≃ᵢ ℍ)
    (H : reflectedRegion ≃ₜ (sheet).source)
    (hH : ∀ z : reflectedRegion, (H z : Space) = point G F (e z))
    (hc : CenterMark F) (hm : MidpointMark F)
    (he : e = 1 ∨ e = R2EOctagonBelyiSide.Action.rotation ^ 4)
    (i : Fin 3) :
    |(∫ p, extend (openSeed H column) (SphereGeneratorAction.coordinates p) i ^ 2
      ∂BolzaSpectralInput.nativeVolume G) - 2.796507| ≤ 0.0000500272 :=
  component_mass_tolerance G F e H hH hc hm he
    (fun _ hC _ ht => KYNativeZMassSliceCertified.q_slice hC ht)
    (fun _ hC _ hq => KYNativeZMassSliceCertified.t_slice hC hq) i

end Bolza.KYBall.KYNativeZMassEndpoint

#print axioms Bolza.KYBall.KYNativeZMassEndpoint.component_mass_tolerance
#print axioms Bolza.KYBall.KYNativeZMassEndpoint.component_mass_tolerance_certified
