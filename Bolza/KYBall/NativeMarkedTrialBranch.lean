/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.OctagonTriangleArea
import Bolza.KYBall.NativeTrialFoldedMoments

/-! On the marked open triangle the native fold reads exactly its literal branch. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.KYBall.NativeMarkedTrialBranch

open GluedCurve MeasureTheory Set Filter Topology
open scoped UpperHalfPlane
open ThinPartFermi (Plane)
open ThinPartCoordinateChambers (V chamber sourceChamber)
open WPNativeBolzaEvaluation (Geometry)
open OctagonTrialFold (extend)
open OctagonTriangleReadout (readout openSeed openSeed_readout)
open KleinOctagonSquare (triangle)
open OctagonTriangleInteriors (reflectedRegion)
open NativeChamberFirstSheet (firstInclusion firstInclusion_openEmbedding piF preimage_chamber)
open R2EOctagonBelyiSide.NormalizedMap (Normalization octagonQuotient)
open R2FMetricTransport.Base (BiholomorphicComparison)

local notation "C" => ThinPartPromotedSheets.charts firstInclusion firstInclusion_openEmbedding 0
local notation "crd" => SphereGeneratorAction.coordinates
local notation "T" => ThinPartRealModel.coordinates '' ThinPartChamberTopology.domain

private theorem chamber_readout (H : reflectedRegion ≃ₜ (C).source)
    {p : Plane} (hp : p ∈ triangle) : crd ((C).symm (readout H p)) ∈ chamber := by
  let w := readout H p
  have hT : w ∈ T := (OctagonTriangleReadout.readout_bijOn H).mapsTo hp
  have hw : w ∈ (C).target := by
    rw [ThinPartPromotedSheets.charts_target]
    exact hT
  change (C).symm w ∈ sourceChamber crd
  rw [← preimage_chamber]
  change piF ((C).symm w) ∈ T
  rw [ThinPartPromotedSheets.charts_projection firstInclusion firstInclusion_openEmbedding piF
    NativeChamberFirstSheet.piF_sheet 0 _ ((C).map_target hw), (C).right_inv hw]
  exact hT

/-- This value identity uses the native fold, including its signed chamber
selection, on the same geometric development as the area formula. -/
theorem folded_branch (G : Geometry) {N : Normalization}
    (F : BiholomorphicComparison (octagonQuotient N)) (e : ℍ ≃ᵢ ℍ)
    (H : reflectedRegion ≃ₜ (C).source)
    (hH : ∀ p : reflectedRegion, (H p : Space) = OctagonMarkedInterior.point G F (e p))
    (f : Plane → V) {p : Plane} (hp : p ∈ triangle) :
    extend (openSeed H f)
      (crd (OctagonMarkedInterior.point G F (e (OctagonReflectedDifferential.lift p)))) = f p := by
  rw [OctagonReflectedDifferential.lift_eq (KleinOctagonMirrorBijection.triangle_d_pos hp),
    ← OctagonTriangleReadout.inverse_readout G F e H hH hp,
    NativeTrialFoldedMoments.extend_eq_on_open_chamber _ (chamber_readout H hp)]
  exact openSeed_readout H f hp

/-- Interior tests may differentiate the actual folded field using the
literal column germ. The same identity applies to the folded load. -/
theorem folded_branch_germ (G : Geometry) {N : Normalization}
    (F : BiholomorphicComparison (octagonQuotient N)) (e : ℍ ≃ᵢ ℍ)
    (H : reflectedRegion ≃ₜ (C).source)
    (hH : ∀ p : reflectedRegion, (H p : Space) = OctagonMarkedInterior.point G F (e p))
    (f : Plane → V) {p : Plane} (hp : p ∈ triangle) :
    (fun q => extend (openSeed H f)
      (crd (OctagonMarkedInterior.point G F (e (OctagonReflectedDifferential.lift q))))) =ᶠ[𝓝 p] f := by
  filter_upwards [OctagonTriangleArea.triangle_open.mem_nhds hp] with q hq
  exact folded_branch G F e H hH f hq

/-- Use the same marked isometry in the native weak-form patch and the
folded-branch readout. -/
def patchIsometry (G : Geometry) {N : Normalization}
    (F : BiholomorphicComparison (octagonQuotient N)) (e : ℍ ≃ᵢ ℍ) : ℍ ≃ᵢ ℍ :=
  ThinPartCayleySchwarz.reflection.trans (e.trans (OctagonMarkedDeveloping.comparisonIsometry G F))

theorem folded_patch_branch (G : Geometry) {N : Normalization}
    (F : BiholomorphicComparison (octagonQuotient N)) (e : ℍ ≃ᵢ ℍ)
    (H : reflectedRegion ≃ₜ (C).source)
    (hH : ∀ p : reflectedRegion, (H p : Space) = OctagonMarkedInterior.point G F (e p))
    (f : Plane → V) {p : Plane} (hp : p ∈ triangle) :
    extend (openSeed H f) (crd (NativeKleinMetric.point G (patchIsometry G F e) p)) = f p := by
  have h := folded_branch G F e H hH f hp
  rw [OctagonReflectedDifferential.lift_eq_reflection_upperPoint
    (KleinOctagonMirrorBijection.triangle_d_pos hp)] at h
  exact h

theorem folded_patch_branch_germ (G : Geometry) {N : Normalization}
    (F : BiholomorphicComparison (octagonQuotient N)) (e : ℍ ≃ᵢ ℍ)
    (H : reflectedRegion ≃ₜ (C).source)
    (hH : ∀ p : reflectedRegion, (H p : Space) = OctagonMarkedInterior.point G F (e p))
    (f : Plane → V) {p : Plane} (hp : p ∈ triangle) :
    (fun q => extend (openSeed H f) (crd (NativeKleinMetric.point G (patchIsometry G F e) q))) =ᶠ[𝓝 p] f := by
  filter_upwards [OctagonTriangleArea.triangle_open.mem_nhds hp] with q hq
  exact folded_patch_branch G F e H hH f hq

end Bolza.KYBall.NativeMarkedTrialBranch

#print axioms Bolza.KYBall.NativeMarkedTrialBranch.folded_branch
#print axioms Bolza.KYBall.NativeMarkedTrialBranch.folded_branch_germ

#print axioms Bolza.KYBall.NativeMarkedTrialBranch.folded_patch_branch
#print axioms Bolza.KYBall.NativeMarkedTrialBranch.folded_patch_branch_germ
