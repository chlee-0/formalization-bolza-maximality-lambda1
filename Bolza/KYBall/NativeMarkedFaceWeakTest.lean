/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.NativeMarkedWallBranchReadout
import Bolza.KYBall.NativeAffineWallInterior
import Batteries.Tactic.OpenPrivate

/-! Native weak tests for the two marked branches at a shared face. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Bolza.KYBall.NativeMarkedFaceWeakTest

open GluedCurve MeasureTheory Set
open scoped ContDiff InnerProductSpace Manifold Topology UpperHalfPlane
open WPNativeBolzaEvaluation (Geometry)
open ThinPartFermi (Plane)
open ThinPartCoordinateChambers (Label motion motion_apply sign)
open NativeChamberLabels (mul)
open R2EOctagonBelyiSide.NormalizedMap (Normalization octagonQuotient)
open R2EOctagonBelyiSide.SectorReflection (mirror)
open R2FMetricTransport.Base (BiholomorphicComparison)
open NativeMarkedClosedChamber (CenterMark MidpointMark)
open NativeMarkedTrialTessellation (TileIndex tileIsometry)
open NativeMarkedTrialSideRigidity (Face faceReflection)
open NativeMarkedTrialC1 (trial tileLabel)
open NativeMarkedTrialFaceChart (tileChartIsometry tileChart_reference tileChart_neighbor)
open NativeMarkedTrialOverlapJets (planeReflection faceLabel)
open NativeMarkedWallBranchReadout (closed_trial_in_chart open_fold_in_chart neighbor_load)
open NativeKleinMetric (point upperPoint)
open NativeKleinPatch (chart chart_target_subset inverse_eq)
open NativeKleinPatchAtlas (chart_density chart_maximal)
open OctagonTriangleInteriors (reflectedRegion)
open OctagonTriangleReadout (openSeed)
open OctagonTrialFold (extend)
open OctagonTrialFaceJets (columns)
open OctagonTrialFaceLoads (load laplacian_motion)
open PaperSkeleton.SurfaceTheta.DoubleTrial.KleinDensity (d)
open NativeChamberFirstSheet (firstInclusion firstInclusion_openEmbedding)
open KleinTrialLaplacian (laplacian)
open KleinAffineWallFlux (affine)
open NativeAffineWallInterior (ae_open_affine_rectangle)
open OctagonTrialColumns (column_contDiffAt swapXY swapXY_defect)

open private swapZX_preserves_disk from Bolza.KYBall.KleinHomogeneousLoad
open private swapZX_contDiffAt from Bolza.KYBall.OctagonTrialColumns

attribute [local instance] T3AxialBaseline.sourcePseudoMetric
  T3AxialBaseline.sourceCharts T3AxialBaseline.sourceManifold

local notation "P" => 𝓘(ℝ, Plane)
local notation "IR" => 𝓘(ℝ, ℝ)
local notation "C₀" => ThinPartPromotedSheets.charts firstInclusion firstInclusion_openEmbedding 0
local notation "coord" => SphereGeneratorAction.coordinates

private theorem signed_columns_contDiffAt (l : Label) (n : Fin 3) {p : Plane}
    (hp : 0 < d p) : ContDiffAt ℝ 2 (fun q => motion l (columns q) n) p := by
  have hs : ContDiffAt ℝ 2 (fun _ : Plane => sign (l.2 n)) p := contDiffAt_const
  simpa only [motion_apply, columns] using
    hs.mul (column_contDiffAt hp (l.1 n + 2))

private theorem reflection_regular (face : Face) {p : Plane} (hp : 0 < d p) :
    0 < d (planeReflection face p) ∧ ContDiffAt ℝ 2 (planeReflection face) p := by
  cases face with
  | axis =>
    change 0 < d (OctagonTrialBoundary.axisReflection p) ∧
      ContDiffAt ℝ 2 OctagonTrialBoundary.axisReflection p
    exact ⟨by simpa [d, OctagonTrialBoundary.axisReflection] using hp, by
      unfold OctagonTrialBoundary.axisReflection
      fun_prop⟩
  | circular => exact ⟨swapZX_preserves_disk hp, swapZX_contDiffAt hp⟩
  | oblique =>
    change 0 < d (swapXY p) ∧ ContDiffAt ℝ 2 swapXY p
    exact ⟨by rwa [swapXY_defect], by unfold swapXY; fun_prop⟩

variable (G : Geometry) (A : ThinPartAmbientL2.Cover G.group G.disjoint)
variable {N : Normalization} (F : BiholomorphicComparison (octagonQuotient N))
variable (hc : CenterMark F) (hm : MidpointMark F)

local notation "μ" => BolzaSpectralInput.nativeVolume G
local notation "H₁" => Reference.H1 G A
local notation "val" => Reference.value G A

/-- With the reference tile on the right and its reflected neighbor on the
left, the actual folded load pairs with each smooth test in the affine box. -/
theorem weak_across_marked_face
    (e : ℍ ≃ᵢ ℍ)
    (he : ∀ z, coord (OctagonMarkedInterior.point G F (e z)) =
      coord (OctagonMarkedInterior.point G F z))
    (H : reflectedRegion ≃ₜ (C₀).source)
    (hH : ∀ z : reflectedRegion, (H z : Space) = OctagonMarkedInterior.point G F (e z))
    {i j : TileIndex} {face : Face} (hrel : (tileIsometry i)⁻¹ * tileIsometry j = faceReflection face)
    (z : ℍ) (n : Fin 3) (u v : H₁) (L : Lp ℝ 2 μ) (t : Space → ℝ)
    (hg : ContMDiff P IR 1 (trial G F hc hm n)) (ht : ContMDiff P IR 1 t)
    (hu : (val u : Space → ℝ) =ᵐ[μ] trial G F hc hm n)
    (hv : (val v : Space → ℝ) =ᵐ[μ] t)
    (hL : (L : Space → ℝ) =ᵐ[μ] fun y => extend (openSeed H load) (coord y) n)
    (M : Plane ≃L[ℝ] Plane) (o : Plane) {a m b c h : ℝ}
    (ham : a < m) (hmb : m < b) (hch : c < h) :
    let B := affine M o
    let I := tileChartIsometry G F i
    let C := chart G I z
    B '' Icc ((a,c) : Plane) (b,h) ⊆ C.target →
    tsupport t ⊆ C.symm '' (B '' (Ioo a b ×ˢ Ioo c h)) →
    (∀ p ∈ B '' (Ioo a m ×ˢ Ioo c h),
      tileIsometry i (mirror (upperPoint p)) ∈ tileIsometry j '' reflectedRegion) →
    (∀ p ∈ B '' (Ioo m b ×ˢ Ioo c h), mirror (upperPoint p) ∈ reflectedRegion) →
    Reference.energy G A u v = inner ℝ L (val v) := by
  intro B I C hRect hs hl hr
  let g := trial G F hc hm n
  let l := tileLabel G F hc hm i
  let f₁ : Plane → ℝ := fun p => motion (mul l (faceLabel face)) (columns (planeReflection face p)) n
  let f₂ : Plane → ℝ := fun p => motion l (columns p) n
  let R₁ := B '' Icc ((a,c) : Plane) (m,h)
  let R₂ := B '' Icc ((m,c) : Plane) (b,h)
  let U₁ := B '' (Ioo a m ×ˢ Ioo c h)
  let U₂ := B '' (Ioo m b ×ˢ Ioo c h)
  have h₁ : R₁ ⊆ C.target := by
    rintro _ ⟨p, hp, rfl⟩
    exact hRect ⟨p, ⟨hp.1, ⟨hp.2.1.trans hmb.le, hp.2.2⟩⟩, rfl⟩
  have h₂ : R₂ ⊆ C.target := by
    rintro _ ⟨p, hp, rfl⟩
    exact hRect ⟨p, ⟨⟨ham.le.trans hp.1.1, hp.1.2⟩, hp.2⟩, rfl⟩
  have hU₁ : U₁ ⊆ C.target := (image_mono KleinWallBranchGerms.open_subset_closed).trans h₁
  have hU₂ : U₂ ⊆ C.target := (image_mono KleinWallBranchGerms.open_subset_closed).trans h₂
  have hG₁ : EqOn (g ∘ point G I) f₁ U₁ := by
    intro p hp
    have hpi := (image_mono subset_closure) (hl p hp)
    have hRead := closed_trial_in_chart G F hc hm n (i := i) (j := j) hpi
    obtain ⟨hcoord, hlabel⟩ := tileChart_neighbor G F hc hm hrel
      (chart_target_subset G I z (hU₁ hp))
    rw [hcoord, hlabel] at hRead
    exact hRead
  have hG₂ : EqOn (g ∘ point G I) f₂ U₂ := by
    intro p hp
    have hpi : tileIsometry i (mirror (upperPoint p)) ∈ tileIsometry i '' closure reflectedRegion :=
      ⟨_, subset_closure (hr p hp), rfl⟩
    have hRead := closed_trial_in_chart G F hc hm n (i := i) (j := i) hpi
    rw [(tileIsometry i).symm_apply_apply, tileChart_reference (chart_target_subset G I z (hU₂ hp))] at hRead
    exact hRead
  letI := LocalMaximalityModelMetric.bundle (gC := G.metric)
  have hpos (p : Plane) (hp : p ∈ C.target) : 0 < ThinPartSourceChartGram.density C.symm p := by
    change 0 < ThinPartSourceChartGram.density (chart G I z).symm p
    rw [chart_density G I z hp]
    have hd : 0 < d p := chart_target_subset G I z hp
    exact one_div_pos.mpr (mul_pos hd (Real.sqrt_pos.mpr hd))
  have hPull := TrialWallChart.ae_chart_inverse G C (chart_maximal G I z) hpos hL
  have hL₁ : ∀ᵐ p ∂volume.restrict R₁, L (C.symm p) = laplacian f₁ p := by
    have h' := (Measure.restrict_mono h₁ le_rfl).absolutelyContinuous.ae_le hPull
    filter_upwards [ae_open_affine_rectangle M o a m c h, h'] with p hp hpL
    have hd := chart_target_subset G I z (hU₁ hp)
    rw [hpL, inverse_eq G I z (hU₁ hp)]
    exact neighbor_load G F hc hm e he H hH hrel hd (hl p hp) n
  have hL₂ : ∀ᵐ p ∂volume.restrict R₂, L (C.symm p) = laplacian f₂ p := by
    have h' := (Measure.restrict_mono h₂ le_rfl).absolutelyContinuous.ae_le hPull
    filter_upwards [ae_open_affine_rectangle M o m b c h, h'] with p hp hpL
    have hd := chart_target_subset G I z (hU₂ hp)
    have hpi : tileIsometry i (mirror (upperPoint p)) ∈ tileIsometry i '' reflectedRegion :=
      ⟨_, hr p hp, rfl⟩
    have hRead := congrFun (open_fold_in_chart G F hc hm e he H hH load (i := i) (j := i) hpi) n
    rw [(tileIsometry i).symm_apply_apply, tileChart_reference hd] at hRead
    rw [hpL, inverse_eq G I z (hU₂ hp), hRead]
    exact (laplacian_motion hd l n).symm
  have hF₁ (p : Plane) (hp : p ∈ R₁) : ContDiffAt ℝ 2 f₁ p := by
    obtain ⟨hd, hsmooth⟩ := reflection_regular face (chart_target_subset G I z (h₁ hp))
    exact (signed_columns_contDiffAt (mul l (faceLabel face)) n hd).comp p hsmooth
  have hF₂ (p : Plane) (hp : p ∈ R₂) : ContDiffAt ℝ 2 f₂ p :=
    signed_columns_contDiffAt l n (chart_target_subset G I z (h₂ hp))
  have hu' := NativeTrialTestSupport.gradient_of_c1_value G A u g hg hu
  have hv' := NativeTrialTestSupport.gradient_of_c1_value G A v t ht hv
  exact NativeAffineWallInterior.weak_of_open_branches_ae G A I z u v L g t hg ht hu' hv' hv
    M o ham hmb hch f₁ f₂ hRect hs hF₁ hF₂ hG₁ hG₂ hL₁ hL₂

end Bolza.KYBall.NativeMarkedFaceWeakTest

#print axioms Bolza.KYBall.NativeMarkedFaceWeakTest.weak_across_marked_face
