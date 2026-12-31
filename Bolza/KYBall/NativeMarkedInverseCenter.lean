/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.NativeMarkedInverseContinuation

/-! A centered inverse law supplies the interior germ of the marked chamber. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Bolza.KYBall.NativeMarkedInverseCenter

open Set Filter Topology GluedCurve
open scoped UpperHalfPlane ContDiff Manifold
open WPNativeBolzaEvaluation (Geometry)
open R2EOctagonBelyiSide.NormalizedMap (Normalization octagonQuotient)
open R2FMetricTransport.Base (BiholomorphicComparison)
open NativeMarkedDiskCoframe (diskMap)
open NativeMarkedClosedChamber (CenterMark)
open NativeMarkedInverseContinuation (chamber coordinate diskMap_complex inverse_germ_on_chamber
  diskPoint_mem_chamber)
open NativeChamberFirstSheet (firstInclusion firstInclusion_openEmbedding)
open KYInverseSchwarzRows (squareInverse)

local notation "firstSheet" => ThinPartHolomorphicSheets.complexCharts
  firstInclusion firstInclusion_openEmbedding 0
local notation "realSheet" => ThinPartPromotedSheets.charts
  firstInclusion firstInclusion_openEmbedding 0
local notation "zeroChart" => CurveAtlas.chart false CurveAtlas.Kind.zero

theorem center_mem_closure_chamber : (0 : ℂ) ∈ closure chamber := by
  let I₀ := UpperHalfPlane.I
  have hI : I₀ ∈ closure OctagonTriangleInteriors.reflectedRegion := by
    rw [NativeMarkedClosedChamber.closure_reflectedRegion_eq]
    refine ⟨I₀, ?_, R2EOctagonBelyiSide.SectorReflection.mirror_center⟩
    rw [SpectralTrace.BolzaTriangleGeometryChamber.chamber.carrier_toConvexPolygon]
    exact SpectralTrace.BolzaTriangleGeometryChamber.chamber.vertex_mem_carrier 0
  have hZero : ThinPartCayleySchwarz.toDisk I₀ I₀ = 0 := by
    unfold ThinPartCayleySchwarz.toDisk
    rw [sub_self, zero_div]
  have hCont : Continuous (fun z : ℍ => ThinPartCayleySchwarz.toDisk I₀ z) :=
    (ThinPartCayleySchwarz.toDisk_analytic I₀).continuous
  have hIn : ThinPartCayleySchwarz.toDisk I₀ I₀ ∈ closure chamber :=
    image_closure_subset_closure_image hCont ⟨I₀, hI, rfl⟩
  rwa [hZero] at hIn

variable (G : Geometry) {N : Normalization} (F : BiholomorphicComparison (octagonQuotient N))
variable (e : ℍ ≃ᵢ ℍ)

theorem diskMap_center (hc : CenterMark F)
    (he : e = 1 ∨ e = R2EOctagonBelyiSide.Action.rotation ^ 4) :
    diskMap G F e 0 = (zeroChart).symm 0 := by
  have hFix : e UpperHalfPlane.I = UpperHalfPlane.I := by
    rcases he with rfl | rfl
    · rfl
    · exact R2EOctagonBelyiSide.Points.r_pow_center 4
  have hBranch : BranchProjection.branch (diskMap G F e 0) = ((0 : ℂ) : OnePoint ℂ) := by
    rw [diskMap, ThinPartCayleySchwarz.fromDisk_zero, hFix]
    change BranchProjection.branch
      (G.projection (OctagonMarkedDeveloping.comparisonIsometry G F UpperHalfPlane.I)) = _
    rw [OctagonMarkedDeveloping.projection_comparisonIsometry]
    exact hc
  have hZero : BranchProjection.branch ((zeroChart).symm 0) = ((0 : ℂ) : OnePoint ℂ) := by
    simpa using BranchProjection.zero_branch_parameter 0 BranchChart.zero_in_domain
  have hFiber : HyperellipticQuotient.projection (diskMap G F e 0) =
      HyperellipticQuotient.projection ((zeroChart).symm 0) :=
    BranchProjection.quotientCoordinate_injective (hBranch.trans hZero.symm)
  have hSingle := (BranchProjection.singleton_coordinate_fiber ((zeroChart).symm 0)).2
    (Or.inr ⟨0, hZero, Or.inl rfl⟩)
  have hMem : diskMap G F e 0 ∈
      HyperellipticQuotient.projection ⁻¹' {HyperellipticQuotient.projection ((zeroChart).symm 0)} := hFiber
  rwa [hSingle, mem_singleton_iff] at hMem

/-- Near the disk center, the first-sheet branch coordinate is the square
of the source coordinate in the finite zero chart. -/
theorem coordinate_eq_square_near_center (hc : CenterMark F)
    (he : e = 1 ∨ e = R2EOctagonBelyiSide.Action.rotation ^ 4)
    (hMap : MapsTo (OctagonMarkedInterior.point G F ∘ e)
      OctagonTriangleInteriors.reflectedRegion (realSheet).source) :
    ∀ᶠ ζ in 𝓝 (0 : ℂ), ζ ∈ chamber →
      coordinate G F e ζ = (zeroChart (diskMap G F e ζ)) ^ 2 := by
  have h0 : diskMap G F e 0 ∈ (zeroChart).source := by
    rw [diskMap_center G F e hc he]
    apply (zeroChart).map_target
    rw [CurveAtlas.chart_target]
    change (0 : ℂ) ∈ BranchChart.parameterDomain
    exact BranchChart.zero_in_domain
  have hNear := (diskMap_complex G F e (show ‖(0 : ℂ)‖ < 1 by norm_num) he).continuousAt.eventually
    ((zeroChart).open_source.mem_nhds h0)
  filter_upwards [hNear] with ζ hZero hζ
  let y := diskMap G F e ζ
  have hBranch : BranchProjection.branch y = ((zeroChart y ^ 2 : ℂ) : OnePoint ℂ) := by
    have hSource : y ∈ (zeroChart).source := hZero
    have ht : zeroChart y ∈ (zeroChart).target := (zeroChart).map_source hSource
    rw [CurveAtlas.chart_target] at ht
    have hb := BranchProjection.zero_branch_parameter (zeroChart y) ht
    rwa [(zeroChart).left_inv hSource] at hb
  obtain ⟨w, hw, rfl⟩ := hζ
  have hSheet : y ∈ (realSheet).source := by
    change diskMap G F e (ThinPartCayleySchwarz.toDisk UpperHalfPlane.I w) ∈ (realSheet).source
    rw [diskMap, ThinPartCayleySchwarz.fromDisk_toDisk]
    exact hMap hw
  rw [ThinPartPromotedSheets.charts_source] at hSheet
  obtain ⟨b, _, hb⟩ := hSheet
  have hc' : BranchProjection.branch y = ((firstSheet y : ℂ) : OnePoint ℂ) := by
    rw [← hb, NativeChamberFirstSheet.first_sheet_apply]
    exact BranchProjection.branch_first (NativeChamberSheetChart.toCurve b)
  exact OnePoint.coe_eq_coe.mp (hc'.symm.trans hBranch)

/-- Once the centered marked inverse is identified, one interior sample
germ follows and propagates across the chamber. -/
theorem inverse_germ_on_chamber_of_center (C : ℝ) (hc : CenterMark F)
    (he : e = 1 ∨ e = R2EOctagonBelyiSide.Action.rotation ^ 4)
    (hMap : MapsTo (OctagonMarkedInterior.point G F ∘ e)
      OctagonTriangleInteriors.reflectedRegion (realSheet).source)
    (hCenter : ∀ᶠ ζ in 𝓝 (0 : ℂ), squareInverse C ((zeroChart (diskMap G F e ζ)) ^ 2) = ζ ^ 2) :
    ∀ ζ ∈ chamber, squareInverse C ∘ coordinate G F e =ᶠ[𝓝 ζ] fun w : ℂ => w ^ 2 := by
  have hNear : ∀ᶠ ζ in 𝓝 (0 : ℂ), ζ ∈ chamber →
      (squareInverse C ∘ coordinate G F e) ζ = ζ ^ 2 := by
    filter_upwards [hCenter, coordinate_eq_square_near_center G F e hc he hMap] with ζ hC hCoord hζ
    change squareInverse C (coordinate G F e ζ) = ζ ^ 2
    rw [hCoord hζ, hC]
  obtain ⟨ζ₀, hAt, hMem⟩ :=
    mem_closure_iff_nhds.mp center_mem_closure_chamber _ (Filter.Eventually.eventually_nhds hNear)
  have hStart : squareInverse C ∘ coordinate G F e =ᶠ[𝓝 ζ₀] fun w : ℂ => w ^ 2 := by
    filter_upwards [hAt, NativeMarkedInverseContinuation.chamber_open.mem_nhds hMem] with z hz hu
    exact hz hu
  exact inverse_germ_on_chamber G F e C he hMap hMem hStart

end Bolza.KYBall.NativeMarkedInverseCenter

#print axioms Bolza.KYBall.NativeMarkedInverseCenter.center_mem_closure_chamber
#print axioms Bolza.KYBall.NativeMarkedInverseCenter.diskMap_center
#print axioms Bolza.KYBall.NativeMarkedInverseCenter.coordinate_eq_square_near_center
#print axioms Bolza.KYBall.NativeMarkedInverseCenter.inverse_germ_on_chamber_of_center
