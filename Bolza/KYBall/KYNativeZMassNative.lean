/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Batteries.Tactic.OpenPrivate
import Bolza.KYBall.KleinChamberMomentIntegrable
import Bolza.KYBall.KYNativeZMassSeed
import Bolza.KYBall.KYNativeZMassColumns
import Bolza.KYBall.KYNativeZPhysicalMassScale

/-! Match a squared component of the folded native trial to the forward
mass integral using the same marked scale and first-sheet comparison. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.KYBall.KYNativeZMassNative

open Filter Set Topology GluedCurve MeasureTheory
open scoped BigOperators UpperHalfPlane Manifold ContDiff
open WPNativeBolzaEvaluation (Geometry)
open R2EOctagonBelyiSide.NormalizedMap (Normalization octagonQuotient)
open R2FMetricTransport.Base (BiholomorphicComparison)
open OctagonMarkedInterior (point)
open OctagonTriangleInteriors (reflectedRegion)
open NativeMarkedClosedChamber (CenterMark MidpointMark)
open NativeMarkedInverseContinuation (chamber coordinate)
open NativeChamberFirstSheet (firstInclusion firstInclusion_openEmbedding)
open OctagonTrialColumns (column column_contDiffAt)
open OctagonTrialFold (extend)
open OctagonTriangleReadout (openSeed openSeed_memLp)
open KleinOctagonSquare (triangle)
open PaperSkeleton.SurfaceTheta.DoubleTrial.KleinDensity (d)
open private box box_subset_disk triangle_subset_box from Bolza.KYBall.KleinChamberMomentIntegrable
open KYNativeZChart (disk branch)
open KYInverseSchwarzRows (squareInverse)
open TrialCertificate.SquareChart (square jacobian)
open ThinPartVertexGaussTensor (tensorIntegral)

attribute [local instance] T3AxialBaseline.sourcePseudoMetric
  T3AxialBaseline.sourceCharts T3AxialBaseline.sourceManifold

local notation "sheet" =>
  ThinPartPromotedSheets.charts firstInclusion firstInclusion_openEmbedding 0
local notation "coords" => ThinPartRealModel.coordinates
local notation "crd" => SphereGeneratorAction.coordinates
local notation "T" => coords '' ThinPartChamberTopology.domain

private theorem folded_square_integrable (G : Geometry) (H : reflectedRegion ≃ₜ (sheet).source)
    (i : Fin 3) :
    Integrable (fun p : Space => extend (openSeed H column) (crd p) i ^ 2)
      (BolzaSpectralInput.nativeVolume G) := by
  have hCont (j : Fin 3) : ContinuousOn (fun p => column p j) {p | 0 < d p} :=
    fun _ hp => (column_contDiffAt hp j).continuousAt.continuousWithinAt
  choose K hK using fun j : Fin 3 =>
    (show IsCompact box from isCompact_Icc).exists_bound_of_continuousOn
      ((hCont j).mono box_subset_disk)
  let B := ∑ j : Fin 3, max (K j) 0
  have hB : 0 ≤ B := Finset.sum_nonneg fun _ _ => le_max_right _ _
  have hBound (j : Fin 3) (p : ThinPartFermi.Plane) (hp : p ∈ triangle) :
      ‖column p j‖ ≤ B :=
    (hK j p (triangle_subset_box hp)).trans
      ((le_max_left (K j) 0).trans (Finset.single_le_sum
        (fun k _ => le_max_right (K k) 0) (Finset.mem_univ j)))
  exact (openSeed_memLp G H column i hB
    (fun j => (hCont j).mono (triangle_subset_box.trans box_subset_disk)) hBound).integrable_sq

set_option maxRecDepth 1800 in
set_option maxHeartbeats 1000000 in
theorem component_integral (G : Geometry) {N : Normalization}
    (F : BiholomorphicComparison (octagonQuotient N)) (e : ℍ ≃ᵢ ℍ)
    (H : reflectedRegion ≃ₜ (sheet).source)
    (hH : ∀ z : reflectedRegion, (H z : Space) = point G F (e z)) {c : ℝ} (hc : 3 ≤ c)
    (he : e = 1 ∨ e = R2EOctagonBelyiSide.Action.rotation ^ 4)
    {ζ₀ : ℂ} (hζ₀ : ζ₀ ∈ chamber)
    (hStart : squareInverse c ∘ coordinate G F e =ᶠ[𝓝 ζ₀] fun w : ℂ => w ^ 2)
    (hCont : ContinuousOn (KYNativeZMassSum.massIntegrand c)
      (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1))
    (i : Fin 3) :
    (∫ p, extend (openSeed H column) (crd p) i ^ 2 ∂BolzaSpectralInput.nativeVolume G) =
      tensorIntegral (KYNativeZMassSum.massIntegrand c) 0 1 0 1 := by
  have hcPos : 0 < c := by linarith only [hc]
  let f := openSeed H column
  obtain ⟨D, _, han, hLift, hCount⟩ := NativeTrialFoldedMoments.first_sheet_integral G f i (folded_square_integrable G H)
  let fromSheet (p : ThinPartFermi.Plane) :=
    ThinPartUniformizingCoefficient.coefficient D p * ∑ j : Fin 3, f (crd ((sheet).symm p)) j ^ 2
  let pulled (x : ThinPartFermi.Plane) :=
    (2 * x.1 * jacobian (KYNativeZSquareChange.parameter x)) *
      fromSheet (TrialCertificate.SquareChart.point (KYNativeZSquareChange.parameter x))
  have hOn : IntegrableOn (KYNativeZMassSum.massIntegrand c) square :=
    (hCont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  have hFubini : (∫ x in square, KYNativeZMassSum.massIntegrand c x) =
      tensorIntegral (KYNativeZMassSum.massIntegrand c) 0 1 0 1 :=
    TrialCertificate.SquareFubini.square_integral_eq_iterated _ hOn
  have hSub : (∫ z in T, fromSheet z) = ∫ x in square, pulled x :=
    KYNativeZSquareChange.first_sheet_substitution fromSheet
  have hLocal : ∀ x ∈ square, 32 * pulled x = KYNativeZMassSum.massIntegrand c x := by
    intro x hx
    have hq : x.1 ∈ Ioo (0 : ℝ) 1 := hx.1
    have ht : x.2 ∈ Ioo (0 : ℝ) 1 := hx.2
    have hT : coords (branch x.1 x.2) ∈ T := by
      rw [← KYNativeZRecordPoint.recordPoint_readout hq ht]
      exact mem_image_of_mem _ (ThinPartGnomonicChamber.chamberPoint_bijOn.1
        (KYNativeZRecordPoint.recordPoint_mem hq ht))
    obtain ⟨ζ, m, hζ, hPoint, hDeriv, hGerm⟩ :=
      KYNativeZInverseSquare.on_square G F e c he H hH hζ₀ hStart x.1 x.2 hq ht
    have hWeight := KYNativeZArea.gram_weight G F e hcPos hq ht hζ hPoint hDeriv hGerm
    have hSeed := KYNativeZMassSeed.seed_readout G F e H hH hcPos hq ht he hζ₀ hStart
    have hDisk := (KYNativeZDiskUniform.disk_norm_le hc
      (Ioo_subset_Icc_self hq) (Ioo_subset_Icc_self ht)).trans_lt (by norm_num : (11 / 12 : ℝ) < 1)
    have hDensity :
        (2 * x.1 * jacobian (x.1 ^ 2, x.2)) *
          ThinPartUniformizingCoefficient.coefficient D (coords (branch x.1 x.2)) =
          KYNativeZArea.density c x.1 x.2 := by
      rw [← NativeChamberRecordDensity.branch_coefficient G D han hLift _ hT]
      exact hWeight
    simp only [pulled, fromSheet, KYNativeZSquareChange.parameter]
    rw [KYNativeZPlanarAlignment.point_eq_branch,
      ← mul_assoc (2 * x.1 * jacobian (x.1 ^ 2, x.2)), hDensity]
    have hSeed' : f (crd ((sheet).symm (coords (branch x.1 x.2)))) =
        column (KleinDiskCoframe.diskToKlein (disk c x.1 x.2)) := hSeed
    have hColumns : KYNativeZMassSum.massIntegrand c x =
        32 * KYNativeZArea.density c x.1 x.2 *
          ∑ j : Fin 3, column (KleinDiskCoframe.diskToKlein (disk c x.1 x.2)) j ^ 2 :=
      KYNativeZMassColumns.mass_eq_column_sum c x hDisk
    rw [hSeed', ← mul_assoc (32 : ℝ) (KYNativeZArea.density c x.1 x.2)]
    exact hColumns.symm
  calc
    _ = 32 * (∫ z in T, fromSheet z) := hCount
    _ = 32 * (∫ x in square, pulled x) := congrArg (fun value : ℝ => 32 * value) hSub
    _ = ∫ x in square, 32 * pulled x := (integral_const_mul _ _).symm
    _ = ∫ x in square, KYNativeZMassSum.massIntegrand c x :=
      setIntegral_congr_fun (isOpen_Ioo.prod isOpen_Ioo).measurableSet hLocal
    _ = _ := hFubini

/-- The bounded scale is selected on the same marked triangle as the raw
native trial, and works for every component of that trial. -/
theorem exists_component_integral (G : Geometry) {N : Normalization}
    (F : BiholomorphicComparison (octagonQuotient N)) (e : ℍ ≃ᵢ ℍ)
    (H : reflectedRegion ≃ₜ (sheet).source)
    (hH : ∀ z : reflectedRegion, (H z : Space) = point G F (e z))
    (hc : CenterMark F) (hm : MidpointMark F)
    (he : e = 1 ∨ e = R2EOctagonBelyiSide.Action.rotation ^ 4)
    (hCont : ∀ C : ℝ, 3 ≤ C → ContinuousOn (KYNativeZMassSum.massIntegrand C)
      (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)) :
    ∃ C ∈ Icc (3125365948503 / 10^12 : ℝ) (3125365953051 / 10^12 : ℝ), ∀ i : Fin 3,
      (∫ p, extend (openSeed H column) (crd p) i ^ 2 ∂BolzaSpectralInput.nativeVolume G) =
        tensorIntegral (KYNativeZMassSum.massIntegrand C) 0 1 0 1 := by
  obtain ⟨C, hC, ζ₀, hζ₀, hStart⟩ := KYNativeZPhysicalMassScale.exists_start G F e hc hm he H hH
  have hClo : 3 ≤ C := (by norm_num : (3 : ℝ) ≤ 3125365948503 / 10^12).trans hC.1
  exact ⟨C, hC, component_integral G F e H hH hClo he hζ₀ hStart (hCont C hClo)⟩

end Bolza.KYBall.KYNativeZMassNative

#print axioms Bolza.KYBall.KYNativeZMassNative.component_integral
#print axioms Bolza.KYBall.KYNativeZMassNative.exists_component_integral
