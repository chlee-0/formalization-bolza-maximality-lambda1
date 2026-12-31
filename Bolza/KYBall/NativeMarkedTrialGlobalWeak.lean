/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.NativeMarkedFaceTestBox
import Bolza.KYBall.NativeMarkedFaceWeakTest
import Bolza.KYBall.NativeMarkedTilePatch
import Bolza.KYBall.NativeMarkedLocalFaceRigidity
import Bolza.KYBall.NativeMarkedTrialVertexLifts
import Bolza.KYBall.NativeMarkedTrialAdmission
import Bolza.KYBall.NativeMarkedTrialFrameResidual
import Bolza.KYBall.OctagonFirstSheetFromMarks
import Bolza.KYBall.AreaResponseL2

/-! The local marked weak equations cover the full native H¹ test domain. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Bolza.KYBall.NativeMarkedTrialGlobalWeak

open GluedCurve MeasureTheory Set
open scoped ContDiff InnerProductSpace Manifold Topology UpperHalfPlane
open WPNativeBolzaEvaluation (Geometry)
open ThinPartFermi (Plane)
open R2EOctagonBelyiSide.NormalizedMap (Normalization octagonQuotient)
open R2FMetricTransport.Base (BiholomorphicComparison)
open NativeMarkedClosedChamber (CenterMark MidpointMark)
open OctagonMarkedDeveloping (comparisonIsometry)
open NativeMarkedTrialTessellation (tileIsometry disjoint_openTiles)
open NativeMarkedTrialKleinCover (kleinOpenTile)
open NativeMarkedTrialLocalWallCover (kleinVertices tileWall interior_or_opposite_tiles_of_upstream)
open NativeMarkedTrialC1 (trial)
open NativeKleinMetric (upperPoint)
open NativeKleinPatch (coordinates_mem_disk upperPoint_coordinates chart)
open KleinOctagonMirrors (coordinates)
open OctagonTriangleInteriors (reflectedRegion)
open OctagonTriangleReadout (openSeed)
open OctagonTrialFold (extend)
open OctagonTrialFaceLoads (load)
open NativeMarkedTrialVertexLifts (vertexLifts punctured_ball_subset_compl_vertexLifts)
open NativeWeakIsolatedLifts (WeakOn weak_of_isolated_lifts)
open NativeMarkedTrialAdmission (contMDiff_trial exists_trial_h1)
open NativeMarkedTrialFrameResidual (literalColumn)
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

/-- The admitted marked column satisfies the global weak equation with its
folded Laplacian on all native H¹ tests. -/
theorem weak_of_marked_trial
    (e : ℍ ≃ᵢ ℍ)
    (he : ∀ z, coord (OctagonMarkedInterior.point G F (e z)) =
      coord (OctagonMarkedInterior.point G F z))
    (H : reflectedRegion ≃ₜ (C₀).source)
    (hH : ∀ z : reflectedRegion, (H z : Space) = OctagonMarkedInterior.point G F (e z))
    (n : Fin 3) (u : H₁) (L : Lp ℝ 2 μ)
    (hu : (val u : Space → ℝ) =ᵐ[μ] trial G F hc hm n)
    (hL : (L : Space → ℝ) =ᵐ[μ] fun y => extend (openSeed H load) (coord y) n) :
    ∀ v : H₁, Reference.energy G A u v = inner ℝ L (val v) := by
  let I := comparisonIsometry G F
  have hg := contMDiff_trial G F hc hm n
  apply weak_of_isolated_lifts G A u L (trial G F hc hm n) hg hu (vertexLifts I)
    (punctured_ball_subset_compl_vertexLifts I)
  intro x hx
  let p := coordinates (I.symm x)
  have hp := coordinates_mem_disk (I.symm x)
  have hpLift : upperPoint p = I.symm x := upperPoint_coordinates _
  have hV : ∀ i, p ∉ kleinVertices i := fun i h => hx ⟨i, h⟩
  rcases interior_or_opposite_tiles_of_upstream (fun hne => disjoint_openTiles hne)
      hp (fun i _ => hV i) with hInside | hFace
  · obtain ⟨i, r, hr, hball⟩ := hInside
    have hop : p ∈ kleinOpenTile i := (hball (Metric.mem_ball_self hr)).1
    obtain ⟨y, hy, heq⟩ := hop
    have hyx : y = I.symm x := (upperPoint_coordinates y).symm.trans
      ((congrArg upperPoint heq).trans hpLift)
    exact NativeMarkedTilePatch.exists_interior_test_patch G A F hc hm e he H hH
      (hyx ▸ hy) n u L hg hu hL
  · obtain ⟨i, j, hij, face, r, hr, hd, hzero, hn, hl⟩ := hFace
    let w := tileWall i face
    obtain ⟨face', hrel⟩ := NativeMarkedLocalFaceRigidity.relative_face_of_opposite_tiles
      G F hc hm hij w hr hd hzero hn (fun q hq => ⟨(hl q hq).1, (hl q hq).2.2.1⟩)
    obtain ⟨M, s, hs, hBox, hOpen, hMem, hLeft, hRight⟩ :=
      NativeMarkedFaceTestBox.exists_face_box G F i j w hr hd hzero hn
        (fun q hq => ⟨(hl q hq).2.1.mpr, (hl q hq).2.2.2.mpr⟩)
    have hx' : comparisonIsometry G F (upperPoint p) = x :=
      (congrArg I hpLift).trans (I.apply_symm_apply x)
    rw [hx'] at hMem
    refine ⟨_, hOpen, hMem, ?_⟩
    intro v t ht htU hv
    exact NativeMarkedFaceWeakTest.weak_across_marked_face G A F hc hm e he H hH hrel
      ((NativeMarkedFaceTestBox.toOriginal i).symm (upperPoint p)) n u v L t
      hg (ht.of_le (by simp)) hu hv.symm hL
      M (coordinates ((NativeMarkedFaceTestBox.toOriginal i).symm (upperPoint p)))
      (a := -s) (m := 0) (b := s) (c := -s) (h := s)
      (neg_lt_zero.mpr hs) hs (by linarith) hBox htU hLeft hRight

/-- The actual marked trial supplies the normalized residual for any chosen KY
frame column. The developing first-sheet chart comes from the two marks. -/
theorem exists_normalized_frame_residual (F : BiholomorphicComparison (octagonQuotient N))
    (hc : CenterMark F) (hm : MidpointMark F) (i : Fin 3) :
    ∃ h : H₁, ∃ r : Lp ℝ 2 μ,
      Reference.mass G A h h = 1 ∧ ‖r‖ ^ 2 ≤ (23 / 10 ^ 16 : ℝ) ∧
      ∀ t, Reference.energy G A h t - (3.83888726 : ℝ) * Reference.mass G A h t =
        inner ℝ r (val t) := by
  obtain ⟨e, _, he, H, hH⟩ := OctagonFirstSheetFromMarks.exists_developing_homeomorph G F hc hm
  obtain ⟨u, hu⟩ := exists_trial_h1 G F hc hm A
  obtain ⟨L, hLoad⟩ := NativeMarkedTrialLoad.exists_load G H literalColumn
  have hL : (L (i + 1) : Space → ℝ) =ᵐ[μ]
      fun y => extend (openSeed H load) (coord y) (i + 1) := hLoad (i + 1)
  have hweak := weak_of_marked_trial G A F hc hm e he H hH (i + 1) (u (i + 1)) (L (i + 1))
    (hu (i + 1)) hL
  apply NativeMarkedTrialFrameResidual.normalize_frame_of_weak G F hc hm e he H hH u i hu
  intro v
  rw [hweak v, AreaResponseL2.real_inner_integral]
  exact integral_congr_ae ((hLoad (i + 1)).mono fun p h =>
    congrArg (fun a : ℝ => a * val v p) h)

/-- Select a comparison with the required axis marks while retaining the
supplied native metric and Sobolev cover. -/
theorem exists_axis_normalized_frame_residual (i : Fin 3) :
    ∃ h : H₁, ∃ r : Lp ℝ 2 μ,
      Reference.mass G A h h = 1 ∧ ‖r‖ ^ 2 ≤ (23 / 10 ^ 16 : ℝ) ∧
      ∀ t, Reference.energy G A h t - (3.83888726 : ℝ) * Reference.mass G A h t =
        inner ℝ r (val t) := by
  obtain ⟨N'⟩ := OctagonMarkedDeveloping.normalization_nonempty
  obtain ⟨F', hcenter, hmidpoint⟩ := OctagonMarkedDeveloping.exists_axis_comparison N'
  exact exists_normalized_frame_residual G A F' hcenter hmidpoint i

end Bolza.KYBall.NativeMarkedTrialGlobalWeak

#print axioms Bolza.KYBall.NativeMarkedTrialGlobalWeak.weak_of_marked_trial
#print axioms Bolza.KYBall.NativeMarkedTrialGlobalWeak.exists_normalized_frame_residual

#print axioms Bolza.KYBall.NativeMarkedTrialGlobalWeak.exists_axis_normalized_frame_residual
