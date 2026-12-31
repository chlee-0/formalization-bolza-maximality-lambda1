/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.KYNativeZIntegral
import Bolza.NativeChamberWalls

/-! Compare the total native integral with the exact quadrature rule
under the 96-copy normalization. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.KYBall.KYNativeZTotalQuadrature

open GluedCurve MeasureTheory Set
open scoped UpperHalfPlane
open WPNativeBolzaEvaluation (Geometry)
open R2EOctagonBelyiSide.NormalizedMap (Normalization octagonQuotient)
open R2FMetricTransport.Base (BiholomorphicComparison)
open NativeChamberFirstSheet (firstInclusion firstInclusion_openEmbedding)
open ThinPartRealModel (coordinates)
open TrialCertificate.SquareChart (square)
open KYNativeZIntegral (MarkedInverseOnSquare pullback signed_integral_iterated)
open KYNativeZQuadrature (Slice square_error sliceError)
open ThinPartVertexGaussTensor (tensorIntegral tensorRule)
open ThinPartVertexLegendreRoots (nodes)
open ThinPartVertexLegendreQuadrature (weight)

attribute [local instance] T3AxialBaseline.sourcePseudoMetric
  T3AxialBaseline.sourceCharts T3AxialBaseline.sourceManifold

local notation "Plane" => ThinPartFermi.Plane
local notation "T" => coordinates '' ThinPartChamberTopology.domain
local notation "sheet" => ThinPartPromotedSheets.charts firstInclusion firstInclusion_openEmbedding 0
local notation "Label" => ThinPartCoordinateChambers.Label
local notation "crd" => SphereGeneratorAction.coordinates
local notation "μ[" G "]" => BolzaSpectralInput.nativeVolume G
local notation "chamber" => ThinPartCoordinateChambers.sourceChamber crd

/-- The exact 23 by 11 rule with the radii of the shorter boundary cover. -/
theorem gauss_23_11_at_three (g : Plane → ℝ)
    (hg : ContinuousOn g (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1))
    {Mq Mt : ℝ} (hMq : 0 ≤ Mq) (hMt : 0 ≤ Mt)
    (Sq : ∀ t ∈ Icc (0 : ℝ) 1, Slice (fun q => g (q, t)) 2 Mq)
    (St : ∀ q ∈ Icc (0 : ℝ) 1, Slice (fun t => g (q, t)) 3 Mt) :
    |tensorIntegral g 0 1 0 1 -
      tensorRule g 0 1 0 1 23 11 (nodes 23) (weight 23 (nodes 23))
        (nodes 11) (weight 11 (nodes 11))| ≤ sliceError 23 2 Mq + sliceError 11 3 Mt :=
  square_error g hg (KYNativeZLegendre.gauss 23 (by decide))
    (KYNativeZLegendre.gauss 11 (by decide)) (by norm_num) (by norm_num) hMq hMt Sq St

/-- The total native integral equals the square integral of the
representative scaled by 96, with 48 chambers and two sheets. -/
theorem total_integral (G : Geometry) {N : Normalization}
    (F : BiholomorphicComparison (octagonQuotient N)) (e : ℍ ≃ᵢ ℍ) {C : ℝ}
    (hC : 0 < C) (hGerm : MarkedInverseOnSquare G F e C)
    (f : Space → ℝ) (hf : Integrable f μ[G])
    (hDeck : ∀ p ∈ T, f (NativeChamberSheetBudgets.hyperellipticDiffeo ((sheet).symm p)) =
      f ((sheet).symm p))
    (hLabels : ∀ a : Label, ∃ lift : Space ≃ₜ Space,
      (∀ p, crd (lift p) = ThinPartCoordinateChambers.motion a (crd p)) ∧
      MeasurePreserving (lift : Space → Space) μ[G] μ[G] ∧
      ∀ p, crd p ∈ ThinPartCoordinateChambers.regular → f (lift p) = f p)
    (g : Plane → ℝ) (hEq : EqOn (fun x => 96 * pullback C f x) g square)
    (hg : ContinuousOn g (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)) :
    (∫ y, f y ∂μ[G]) = tensorIntegral g 0 1 0 1 := by
  letI := LocalMaximalityModelMetric.bundle (gC := G.metric)
  have hCount : (∫ y, f y ∂μ[G]) = 48 * ∫ y in chamber, f y ∂μ[G] :=
    NativeChamberWalls.integral_48_of_labels G f hf hLabels
  let u : Plane → ℝ := fun x => (1 / 96 : ℝ) * g x
  have hRead : EqOn (pullback C f) u square := by
    intro x hx
    change pullback C f x = (1 / 96 : ℝ) * g x
    rw [← hEq hx]
    ring
  have hu : ContinuousOn u (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := hg.const_mul _
  rw [hCount, signed_integral_iterated G F e hC hGerm f hf hDeck u hRead hu]
  simp only [tensorIntegral, u, intervalIntegral.integral_const_mul]
  ring

/-- The error for the total native integral uses the 96-copy boundary
constants and the exact rule at radii two and three. -/
theorem total_integral_error (G : Geometry) {N : Normalization}
    (F : BiholomorphicComparison (octagonQuotient N)) (e : ℍ ≃ᵢ ℍ) {C : ℝ}
    (hC : 0 < C) (hGerm : MarkedInverseOnSquare G F e C)
    (f : Space → ℝ) (hf : Integrable f μ[G])
    (hDeck : ∀ p ∈ T, f (NativeChamberSheetBudgets.hyperellipticDiffeo ((sheet).symm p)) =
      f ((sheet).symm p))
    (hLabels : ∀ a : Label, ∃ lift : Space ≃ₜ Space,
      (∀ p, crd (lift p) = ThinPartCoordinateChambers.motion a (crd p)) ∧
      MeasurePreserving (lift : Space → Space) μ[G] μ[G] ∧
      ∀ p, crd p ∈ ThinPartCoordinateChambers.regular → f (lift p) = f p)
    (g : Plane → ℝ) (hEq : EqOn (fun x => 96 * pullback C f x) g square)
    (hg : ContinuousOn g (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1))
    {Mq Mt : ℝ} (hMq : 0 ≤ Mq) (hMt : 0 ≤ Mt)
    (Sq : ∀ t ∈ Icc (0 : ℝ) 1, Slice (fun q => g (q, t)) 2 Mq)
    (St : ∀ q ∈ Icc (0 : ℝ) 1, Slice (fun t => g (q, t)) 3 Mt) :
    |(∫ y, f y ∂μ[G]) - tensorRule g 0 1 0 1 23 11 (nodes 23) (weight 23 (nodes 23))
        (nodes 11) (weight 11 (nodes 11))| ≤ sliceError 23 2 Mq + sliceError 11 3 Mt := by
  rw [total_integral G F e hC hGerm f hf hDeck hLabels g hEq hg]
  exact gauss_23_11_at_three g hg hMq hMt Sq St

end Bolza.KYBall.KYNativeZTotalQuadrature

#print axioms Bolza.KYBall.KYNativeZTotalQuadrature.gauss_23_11_at_three
#print axioms Bolza.KYBall.KYNativeZTotalQuadrature.total_integral
#print axioms Bolza.KYBall.KYNativeZTotalQuadrature.total_integral_error
