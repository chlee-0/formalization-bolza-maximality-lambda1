/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.NativeMarkedWallBranchReadout
import Bolza.KYBall.NativeKleinWallInterior

/-! Native weak tests supported in the interior of any marked tile. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Bolza.KYBall.NativeMarkedTileInteriorTest

open GluedCurve MeasureTheory Set
open scoped ContDiff InnerProductSpace Manifold Topology UpperHalfPlane
open WPNativeBolzaEvaluation (Geometry)
open ThinPartFermi (Plane)
open ThinPartCoordinateChambers (motion motion_apply sign)
open R2EOctagonBelyiSide.NormalizedMap (Normalization octagonQuotient)
open R2EOctagonBelyiSide.SectorReflection (mirror)
open R2FMetricTransport.Base (BiholomorphicComparison)
open NativeMarkedClosedChamber (CenterMark MidpointMark)
open NativeMarkedTrialTessellation (TileIndex tileIsometry)
open NativeMarkedTrialC1 (trial tileLabel)
open NativeMarkedTrialFaceChart (tileChartIsometry tileChart_reference)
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

attribute [local instance] T3AxialBaseline.sourcePseudoMetric
  T3AxialBaseline.sourceCharts T3AxialBaseline.sourceManifold

local notation "P" => 𝓘(ℝ, Plane)
local notation "IR" => 𝓘(ℝ, ℝ)
local notation "C₀" => ThinPartPromotedSheets.charts firstInclusion firstInclusion_openEmbedding 0
local notation "coord" => SphereGeneratorAction.coordinates

variable (G : Geometry) (A : ThinPartAmbientL2.Cover G.group G.disjoint)
variable {N : Normalization} (F : BiholomorphicComparison (octagonQuotient N))
variable (hc : CenterMark F) (hm : MidpointMark F)

local notation "μ" => BolzaSpectralInput.nativeVolume G
local notation "H₁" => Reference.H1 G A
local notation "val" => Reference.value G A

/-- The literal signed branch gives the weak equation for tests supported
in a native chart rectangle within any one open tile. -/
theorem weak_in_open_tile
    (e : ℍ ≃ᵢ ℍ)
    (he : ∀ z, coord (OctagonMarkedInterior.point G F (e z)) =
      coord (OctagonMarkedInterior.point G F z))
    (H : reflectedRegion ≃ₜ (C₀).source)
    (hH : ∀ z : reflectedRegion, (H z : Space) = OctagonMarkedInterior.point G F (e z))
    (i : TileIndex) (z : ℍ) (n : Fin 3)
    (u v : H₁) (L : Lp ℝ 2 μ) (t : Space → ℝ)
    (hg : ContMDiff P IR 1 (trial G F hc hm n)) (ht : ContMDiff P IR 1 t)
    (hu : (val u : Space → ℝ) =ᵐ[μ] trial G F hc hm n)
    (hv : (val v : Space → ℝ) =ᵐ[μ] t)
    (hL : (L : Space → ℝ) =ᵐ[μ] fun y => extend (openSeed H load) (coord y) n)
    {a b c h : ℝ} (hab : a < b) (hch : c < h)
    (hRect : Icc ((a,c) : Plane) (b,h) ⊆ (chart G (tileChartIsometry G F i) z).target)
    (hTile : ∀ p ∈ Icc ((a,c) : Plane) (b,h), mirror (upperPoint p) ∈ reflectedRegion)
    (hs : tsupport t ⊆ (chart G (tileChartIsometry G F i) z).symm '' (Ioo a b ×ˢ Ioo c h)) :
    Reference.energy G A u v = inner ℝ L (val v) := by
  let I := tileChartIsometry G F i
  let C := chart G I z
  let g := trial G F hc hm n
  let label := tileLabel G F hc hm i
  let f : Plane → ℝ := fun p => motion label (columns p) n
  letI := LocalMaximalityModelMetric.bundle (gC := G.metric)
  have hpos (p : Plane) (hp : p ∈ C.target) :
      0 < ThinPartSourceChartGram.density C.symm p := by
    rw [show C = chart G I z from rfl, chart_density G I z hp]
    have hd : 0 < d p := chart_target_subset G I z hp
    exact one_div_pos.mpr (mul_pos hd (Real.sqrt_pos.mpr hd))
  have hG : EqOn (g ∘ point G I) f (Ioo a b ×ˢ Ioo c h) := by
    intro p hp
    have hpc := KleinWallBranchGerms.open_subset_closed hp
    have hpi : tileIsometry i (mirror (upperPoint p)) ∈ tileIsometry i '' closure reflectedRegion :=
      ⟨_, subset_closure (hTile p hpc), rfl⟩
    have hRead := NativeMarkedWallBranchReadout.closed_trial_in_chart G F hc hm n hpi
    rw [(tileIsometry i).symm_apply_apply, tileChart_reference (chart_target_subset G I z (hRect hpc))] at hRead
    exact hRead
  have hf (p : Plane) (hp : p ∈ Icc ((a,c) : Plane) (b,h)) : ContDiffAt ℝ 2 f p := by
    have hd : 0 < d p := chart_target_subset G I z (hRect hp)
    have hsign : ContDiffAt ℝ 2 (fun _ : Plane => sign (label.2 n)) p := contDiffAt_const
    simpa only [f, motion_apply, columns] using
      hsign.mul (OctagonTrialColumns.column_contDiffAt hd (label.1 n + 2))
  have hPull := TrialWallChart.ae_chart_inverse G C (chart_maximal G I z) hpos hL
  have hLoad : ∀ᵐ p ∂volume.restrict (Icc ((a,c) : Plane) (b,h)),
      L (C.symm p) = KleinTrialLaplacian.laplacian f p := by
    have h' := (Measure.restrict_mono hRect le_rfl).absolutelyContinuous.ae_le hPull
    filter_upwards [ae_restrict_mem measurableSet_Icc, h'] with p hp hpL
    have hpi : tileIsometry i (mirror (upperPoint p)) ∈ tileIsometry i '' reflectedRegion :=
      ⟨_, hTile p hp, rfl⟩
    have hd := chart_target_subset G I z (hRect hp)
    have hRead := congrFun
      (NativeMarkedWallBranchReadout.open_fold_in_chart G F hc hm e he H hH load hpi) n
    rw [(tileIsometry i).symm_apply_apply, tileChart_reference hd] at hRead
    rw [hpL, inverse_eq G I z (hRect hp), hRead]
    exact (laplacian_motion hd label n).symm
  have hgu := NativeTrialTestSupport.gradient_of_c1_value G A u g hg hu
  have hgv := NativeTrialTestSupport.gradient_of_c1_value G A v t ht hv
  let m := (a + b) / 2
  have ham : a < m := by dsimp only [m]; linarith
  have hmb : m < b := by dsimp only [m]; linarith
  have hLeft : Icc ((a,c) : Plane) (m,h) ⊆ Icc ((a,c) : Plane) (b,h) :=
    fun p hp => ⟨hp.1, ⟨hp.2.1.trans hmb.le, hp.2.2⟩⟩
  have hRight : Icc ((m,c) : Plane) (b,h) ⊆ Icc ((a,c) : Plane) (b,h) :=
    fun p hp => ⟨⟨ham.le.trans hp.1.1, hp.1.2⟩, hp.2⟩
  apply NativeKleinWallInterior.weak_of_open_branches_ae G A I z u v L g t hg ht hgu hgv hv
    ham hmb hch hRect hs f f (fun p hp => hf p (hLeft hp)) (fun p hp => hf p (hRight hp))
  · intro p hp
    exact hG (show p ∈ Ioo a b ×ˢ Ioo c h from ⟨⟨hp.1.1, hp.1.2.trans hmb⟩, hp.2⟩)
  · intro p hp
    exact hG (show p ∈ Ioo a b ×ˢ Ioo c h from ⟨⟨ham.trans hp.1.1, hp.1.2⟩, hp.2⟩)
  · exact (Measure.restrict_mono hLeft le_rfl).absolutelyContinuous.ae_le hLoad
  · exact (Measure.restrict_mono hRight le_rfl).absolutelyContinuous.ae_le hLoad

end Bolza.KYBall.NativeMarkedTileInteriorTest

#print axioms Bolza.KYBall.NativeMarkedTileInteriorTest.weak_in_open_tile
