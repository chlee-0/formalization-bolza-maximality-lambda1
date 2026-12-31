/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.NativeMarkedTileInteriorTest
import Bolza.KYBall.NativeKleinTestRectangle
import Bolza.KYBall.NativeWeakIsolatedLifts
import Batteries.Tactic.OpenPrivate

/-! Open native weak-test patches at lifts in the interior of a marked tile. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Bolza.KYBall.NativeMarkedTilePatch

open GluedCurve MeasureTheory Set
open scoped ContDiff Manifold Topology UpperHalfPlane
open WPNativeBolzaEvaluation (Geometry)
open ThinPartFermi (Plane)
open R2EOctagonBelyiSide.NormalizedMap (Normalization octagonQuotient)
open R2EOctagonBelyiSide.SectorReflection (mirror)
open R2FMetricTransport.Base (BiholomorphicComparison)
open NativeMarkedClosedChamber (CenterMark MidpointMark)
open NativeMarkedTrialTessellation (TileIndex tileIsometry)
open NativeMarkedTrialC1 (trial)
open NativeMarkedTrialFaceChart (tileChartIsometry)
open NativeKleinMetric (upperPoint)
open NativeKleinPatch (chart upperChart upperPoint_coordinates)
open OctagonMarkedDeveloping (comparisonIsometry)
open OctagonTriangleInteriors (reflectedRegion)
open OctagonTriangleReadout (openSeed)
open OctagonTrialFold (extend)
open OctagonTrialFaceLoads (load)
open NativeChamberFirstSheet (firstInclusion firstInclusion_openEmbedding)

open private reflection_eq_mirror from Bolza.KYBall.NativeMarkedTrialFaceChart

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

/-- Each lifted interior point has an open neighborhood in the actual
surface on which the full supported smooth-test identity holds. -/
theorem exists_interior_test_patch
    (e : ℍ ≃ᵢ ℍ)
    (he : ∀ z, coord (OctagonMarkedInterior.point G F (e z)) =
      coord (OctagonMarkedInterior.point G F z))
    (H : reflectedRegion ≃ₜ (C₀).source)
    (hH : ∀ z : reflectedRegion, (H z : Space) = OctagonMarkedInterior.point G F (e z))
    {i : TileIndex} {x : ℍ} (hx : (comparisonIsometry G F).symm x ∈ tileIsometry i '' reflectedRegion)
    (n : Fin 3) (u : H₁) (L : Lp ℝ 2 μ)
    (hg : ContMDiff P IR 1 (trial G F hc hm n))
    (hu : (val u : Space → ℝ) =ᵐ[μ] trial G F hc hm n)
    (hL : (L : Space → ℝ) =ᵐ[μ] fun y => extend (openSeed H load) (coord y) n) :
    ∃ U : Set Space, IsOpen U ∧ G.projection x ∈ U ∧
      NativeWeakIsolatedLifts.WeakOn G A u L U := by
  let I := tileChartIsometry G F i
  let z := I.symm x
  have hIz : I z = x := I.apply_symm_apply x
  have hI (w : ℍ) : I w = comparisonIsometry G F (tileIsometry i (mirror w)) := by
    change comparisonIsometry G F (tileIsometry i (ThinPartCayleySchwarz.reflection w)) = _
    rw [reflection_eq_mirror]
  have hz : mirror z ∈ reflectedRegion := by
    obtain ⟨y, hy, hxy⟩ := hx
    have hh := congrArg (comparisonIsometry G F).symm ((hI z).symm.trans hIz)
    rw [(comparisonIsometry G F).symm_apply_apply] at hh
    rw [← (tileIsometry i).injective (hxy.trans hh.symm)]
    exact hy
  let V := upperChart '' (mirror ⁻¹' reflectedRegion)
  have hV : IsOpen V :=
    upperChart.isOpen_image_of_subset_source
      (OctagonReflectedClosure.reflectedRegion_open.preimage OctagonReflectedClosure.mirror_continuous)
      (subset_univ _)
  have hp : KleinOctagonMirrors.coordinates z ∈ V := ⟨z, hz, rfl⟩
  obtain ⟨r, hr, hRect, hOpen, hmem⟩ :=
    NativeKleinTestRectangle.exists_test_rectangle G I z hV hp
  rw [hIz] at hmem
  refine ⟨_, hOpen, hmem, ?_⟩
  intro v t ht hs hv
  let p := KleinOctagonMirrors.coordinates z
  apply NativeMarkedTileInteriorTest.weak_in_open_tile G A F hc hm e he H hH
    i z n u v L t hg (ht.of_le (by simp)) hu hv.symm hL
    (a := p.1-r) (b := p.1+r) (c := p.2-r) (h := p.2+r)
  · linarith
  · linarith
  · exact fun _ hq => (hRect hq).1
  · intro q hq
    obtain ⟨w, hw, rfl⟩ := (hRect hq).2
    change mirror w ∈ reflectedRegion at hw
    simpa only [show upperChart w = KleinOctagonMirrors.coordinates w from rfl,
      upperPoint_coordinates] using hw
  · exact hs

end Bolza.KYBall.NativeMarkedTilePatch

#print axioms Bolza.KYBall.NativeMarkedTilePatch.exists_interior_test_patch
