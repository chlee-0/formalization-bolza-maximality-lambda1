/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.KYNativeZArea
import Bolza.KYBall.KYNativeZSquareChange
import Bolza.KYBall.KYNativeZLegendre
import Bolza.KYBall.TrialCertificate.SquareFubini

/-! Pull the native signed chamber integral back to the forward
unit square used by the tensor quadrature. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.KYBall.KYNativeZIntegral

open Bundle GluedCurve CurveAtlas MeasureTheory Set Filter Topology
open scoped UpperHalfPlane Manifold
open WPNativeBolzaEvaluation (Geometry)
open R2EOctagonBelyiSide.NormalizedMap (Normalization octagonQuotient)
open R2FMetricTransport.Base (BiholomorphicComparison)
open NativeMarkedDiskCoframe (diskMap)
open KYNativeZChart (branch)
open KYNativeZArea (density gram_weight)
open KYNativeZRecordPoint (recordPoint recordPoint_mem recordPoint_readout)
open KYInverseSchwarzRows (squareInverse)
open ThinPartRealModel (coordinates)
open TrialCertificate.SquareChart (square point jacobian)
open KYNativeZQuadrature (Slice sliceError)
open ThinPartVertexGaussTensor (tensorIntegral tensorRule)
open ThinPartVertexLegendreRoots (nodes)
open ThinPartVertexLegendreQuadrature (weight)

attribute [local instance] T3AxialBaseline.sourcePseudoMetric
  T3AxialBaseline.sourceCharts T3AxialBaseline.sourceManifold

local notation "Plane" => ThinPartFermi.Plane
local notation "T" => coordinates '' ThinPartChamberTopology.domain
local notation "sheet" => ThinPartPromotedSheets.charts NativeChamberFirstSheet.firstInclusion
  NativeChamberFirstSheet.firstInclusion_openEmbedding 0
local notation "chamber" => ThinPartCoordinateChambers.sourceChamber SphereGeneratorAction.coordinates

/-- The local inverse law on each graph point for a single marked comparison. -/
def MarkedInverseOnSquare (G : Geometry) {N : Normalization}
    (F : BiholomorphicComparison (octagonQuotient N)) (e : ℍ ≃ᵢ ℍ) (C : ℝ) : Prop :=
  ∀ q t : ℝ, ∀ (hq : q ∈ Ioo (0 : ℝ) 1) (ht : t ∈ Ioo (0 : ℝ) 1),
    let p := recordPoint q t
    let a := NativeConeWPRecordPoint.center p (recordPoint_mem hq ht)
    let k : Kind := .graph a.1 a.2
    let readout := (chart false k : Space → ℂ) ∘ diskMap G F e
    ∃ ζ m : ℂ, ‖ζ‖ < 1 ∧ diskMap G F e ζ = inclusion false a.1 ∧
      HasDerivAt readout m ζ ∧ squareInverse C ∘ readout =ᶠ[𝓝 ζ] fun u : ℂ => u ^ 2

/-- The forward square pullback of a signed native integrand on one sheet. -/
def pullback (C : ℝ) (f : Space → ℝ) (x : Plane) : ℝ :=
  density C x.1 x.2 * f ((sheet).symm (coordinates (branch x.1 x.2)))

/-- The native chamber consists of two sheets. Equality under the deck
map lets the first-sheet density represent both contributions. -/
theorem signed_integral (G : Geometry) {N : Normalization}
    (F : BiholomorphicComparison (octagonQuotient N)) (e : ℍ ≃ᵢ ℍ) {C : ℝ} (hC : 0 < C)
    (hGerm : MarkedInverseOnSquare G F e C) (f : Space → ℝ)
    (hf : Integrable f (BolzaSpectralInput.nativeVolume G))
    (hDeck : ∀ p ∈ T, f (NativeChamberSheetBudgets.hyperellipticDiffeo ((sheet).symm p)) =
      f ((sheet).symm p)) :
    (∫ y in chamber, f y ∂BolzaSpectralInput.nativeVolume G) =
      2 * ∫ x in square, pullback C f x := by
  letI := LocalMaximalityModelMetric.bundle (gC := G.metric)
  obtain ⟨H, _, han, hlift, hInt⟩ := NativeChamberFirstSheet.first_sheet_signed_integral G f hf hDeck
  have hSheet : (∫ y in chamber, f y ∂BolzaSpectralInput.nativeVolume G) =
      2 * ∫ p in T, ThinPartUniformizingCoefficient.coefficient H p * f ((sheet).symm p) := hInt
  rw [hSheet, KYNativeZSquareChange.first_sheet_substitution
    (fun p => ThinPartUniformizingCoefficient.coefficient H p * f ((sheet).symm p))]
  apply congrArg (fun u : ℝ => 2 * u)
  apply setIntegral_congr_fun (isOpen_Ioo.prod isOpen_Ioo).measurableSet
  intro x hx
  have hq : x.1 ∈ Ioo (0 : ℝ) 1 := hx.1
  have ht : x.2 ∈ Ioo (0 : ℝ) 1 := hx.2
  have hT : coordinates (branch x.1 x.2) ∈ T := by
    rw [← recordPoint_readout hq ht]
    exact mem_image_of_mem _ (ThinPartGnomonicChamber.chamberPoint_bijOn.1 (recordPoint_mem hq ht))
  obtain ⟨ζ, m, hζ, hp, hm, he⟩ := hGerm x.1 x.2 hq ht
  have hw := gram_weight G F e hC hq ht hζ hp hm he
  change (2 * x.1 * jacobian (x.1 ^ 2, x.2)) *
    (ThinPartUniformizingCoefficient.coefficient H (point (x.1 ^ 2, x.2)) *
      f ((sheet).symm (point (x.1 ^ 2, x.2)))) = pullback C f x
  rw [KYNativeZPlanarAlignment.point_eq_branch,
    ← NativeChamberRecordDensity.branch_coefficient G H han hlift _ hT, ← mul_assoc, hw] <;> rfl

/-- A continuous representative on the closed square determines the
same signed integral. Its values on the boundary may come from the
analytic formulas used by the quadrature. -/
theorem signed_integral_iterated (G : Geometry) {N : Normalization}
    (F : BiholomorphicComparison (octagonQuotient N)) (e : ℍ ≃ᵢ ℍ) {C : ℝ} (hC : 0 < C)
    (hGerm : MarkedInverseOnSquare G F e C) (f : Space → ℝ)
    (hf : Integrable f (BolzaSpectralInput.nativeVolume G))
    (hDeck : ∀ p ∈ T, f (NativeChamberSheetBudgets.hyperellipticDiffeo ((sheet).symm p)) =
      f ((sheet).symm p))
    (g : Plane → ℝ) (hEq : EqOn (pullback C f) g square)
    (hg : ContinuousOn g (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)) :
    (∫ y in chamber, f y ∂BolzaSpectralInput.nativeVolume G) =
      2 * tensorIntegral g 0 1 0 1 := by
  have hOn : IntegrableOn g square :=
    (hg.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  have hCongr : (∫ x in square, pullback C f x) = ∫ x in square, g x :=
    setIntegral_congr_fun (isOpen_Ioo.prod isOpen_Ioo).measurableSet hEq
  rw [signed_integral G F e hC hGerm f hf hDeck, hCongr,
    TrialCertificate.SquareFubini.square_integral_eq_iterated _ hOn] <;> rfl

/-- The exact anisotropic rule for a signed native chamber integral,
with the analytic slice bounds supplied for its closed-square representative. -/
theorem signed_integral_error (G : Geometry) {N : Normalization}
    (F : BiholomorphicComparison (octagonQuotient N)) (e : ℍ ≃ᵢ ℍ) {C : ℝ} (hC : 0 < C)
    (hGerm : MarkedInverseOnSquare G F e C) (f : Space → ℝ)
    (hf : Integrable f (BolzaSpectralInput.nativeVolume G))
    (hDeck : ∀ p ∈ T, f (NativeChamberSheetBudgets.hyperellipticDiffeo ((sheet).symm p)) =
      f ((sheet).symm p))
    (g : Plane → ℝ) (hEq : EqOn (pullback C f) g square)
    (hg : ContinuousOn g (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1))
    (n : ℕ) (hn : 2 ≤ n) {Mq Mt : ℝ} (hMq : 0 ≤ Mq) (hMt : 0 ≤ Mt)
    (Sq : ∀ t ∈ Icc (0 : ℝ) 1, Slice (fun q => g (q, t)) 2 Mq)
    (St : ∀ q ∈ Icc (0 : ℝ) 1, Slice (fun t => g (q, t)) 3 Mt) :
    |(∫ y in chamber, f y ∂BolzaSpectralInput.nativeVolume G) -
      2 * tensorRule g 0 1 0 1 23 n (nodes 23) (weight 23 (nodes 23))
        (nodes n) (weight n (nodes n))| ≤
      2 * (sliceError 23 2 Mq + sliceError n 3 Mt) := by
  rw [signed_integral_iterated G F e hC hGerm f hf hDeck g hEq hg,
    ← mul_sub, abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num)]
  have hRule := KYNativeZQuadrature.square_error g hg (KYNativeZLegendre.gauss 23 (by decide))
    (KYNativeZLegendre.gauss n hn) (by norm_num) (by norm_num) hMq hMt Sq St
  exact mul_le_mul_of_nonneg_left hRule (by norm_num)

end Bolza.KYBall.KYNativeZIntegral

#print axioms Bolza.KYBall.KYNativeZIntegral.signed_integral
#print axioms Bolza.KYBall.KYNativeZIntegral.signed_integral_iterated
#print axioms Bolza.KYBall.KYNativeZIntegral.signed_integral_error
