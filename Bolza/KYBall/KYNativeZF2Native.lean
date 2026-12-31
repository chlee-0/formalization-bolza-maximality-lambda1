/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Batteries.Tactic.OpenPrivate
import Bolza.KYBall.KYNativeZMassNative
import Bolza.KYBall.KYNativeZNineValueContinuity
import Bolza.KYBall.KYNativeZTotalQuadrature

/-! The raw fourth mass moment of the native folded trial on the supplied
marked chart. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.KYBall.KYNativeZF2Native

open GluedCurve Set Filter Topology MeasureTheory
open scoped UpperHalfPlane BigOperators
open WPNativeBolzaEvaluation (Geometry)
open R2EOctagonBelyiSide.NormalizedMap (Normalization octagonQuotient)
open R2FMetricTransport.Base (BiholomorphicComparison)
open OctagonMarkedInterior (point)
open OctagonTriangleInteriors (reflectedRegion)
open NativeMarkedInverseContinuation (chamber coordinate)
open NativeChamberFirstSheet (firstInclusion firstInclusion_openEmbedding)
open ThinPartCoordinateChambers (V Label motion radiusSq radiusSq_motion sign sign_sq sign_abs)
open OctagonTrialFold (extend normalize_exists closedChamber normalized_unique)
open OctagonTriangleReadout (openSeed openSeed_memLp)
open OctagonTrialColumns (column column_contDiffAt)
open ThinPartFermi (Plane)
open TrialCertificate.SquareChart (square)
open ThinPartVertexGaussTensor (tensorIntegral)
open KYNativeZChart (disk branch)
open KYNativeZNineValueAnalytic (f2C valueRows_real)
open private coordinates_deck from Bolza.KYBall.NativeTrialFoldedMoments
open private diskTrial translate turn from Bolza.KYBall.KYNativeZMassSum
open private box box_subset_disk triangle_subset_box from Bolza.KYBall.KleinChamberMomentIntegrable

attribute [local instance] T3AxialBaseline.sourcePseudoMetric
  T3AxialBaseline.sourceCharts T3AxialBaseline.sourceManifold

local notation "sheet" => ThinPartPromotedSheets.charts firstInclusion firstInclusion_openEmbedding 0
local notation "crd" => SphereGeneratorAction.coordinates
local notation "coords" => ThinPartRealModel.coordinates
local notation "T" => coords '' ThinPartChamberTopology.domain
local notation "μ[" G "]" => BolzaSpectralInput.nativeVolume G

/-- The square of the sum of the three raw squared components. -/
def rawF2 (H : reflectedRegion ≃ₜ (sheet).source) (p : Space) : ℝ :=
  radiusSq (extend (openSeed H column) (crd p)) ^ 2

private theorem radiusSq_symm (g : Label) (x : V) : radiusSq ((motion g).symm x) = radiusSq x := by
  simpa only [ContinuousLinearEquiv.apply_symm_apply] using
    (radiusSq_motion g ((motion g).symm x)).symm

theorem folded_radiusSq_motion (seed : V → V) (g : Label) (x : V) :
    radiusSq (extend seed (motion g x)) = radiusSq (extend seed x) := by
  let a := (normalize_exists x).choose
  let b := (normalize_exists (motion g x)).choose
  have ha : motion a x ∈ closedChamber := (normalize_exists x).choose_spec
  have hb : motion b (motion g x) ∈ closedChamber := (normalize_exists (motion g x)).choose_spec
  have hb' : motion (NativeChamberLabels.mul b g) x ∈ closedChamber := by
    simpa only [NativeChamberLabels.motion_mul] using hb
  have he : motion b (motion g x) = motion a x := by
    simpa only [NativeChamberLabels.motion_mul] using normalized_unique hb' ha
  change radiusSq ((motion b).symm (seed (motion b (motion g x)))) =
    radiusSq ((motion a).symm (seed (motion a x)))
  rw [radiusSq_symm, radiusSq_symm, he]

private theorem rawF2_integrable (G : Geometry) (H : reflectedRegion ≃ₜ (sheet).source) :
    Integrable (rawF2 H) μ[G] := by
  let f : Plane → V := fun p i => column p i ^ 2
  have hCont (i : Fin 3) : ContinuousOn (fun p => f p i) box :=
    fun p hp => (((column_contDiffAt (box_subset_disk hp) i).continuousAt).pow 2).continuousWithinAt
  choose K hK using fun i : Fin 3 =>
    (show IsCompact box from isCompact_Icc).exists_bound_of_continuousOn (hCont i)
  let B := ∑ i : Fin 3, max (K i) 0
  have hB : 0 ≤ B := Finset.sum_nonneg fun _ _ => le_max_right _ _
  have hBound (i : Fin 3) (p : Plane) (hp : p ∈ KleinOctagonSquare.triangle) :
      ‖f p i‖ ≤ B :=
    (hK i p (triangle_subset_box hp)).trans ((le_max_left (K i) 0).trans
      (Finset.single_le_sum (fun k _ => le_max_right _ _) (Finset.mem_univ i)))
  have hSq (i : Fin 3) :
      MemLp (fun p : Space => extend (openSeed H column) (crd p) i ^ 2) 2 μ[G] := by
    refine (memLp_congr_ae (Eventually.of_forall fun p => ?_)).mp
      ((openSeed_memLp G H f i hB (fun j => (hCont j).mono triangle_subset_box) hBound).norm)
    let a := (normalize_exists (crd p)).choose
    let x := motion a (crd p)
    let j := a.1.symm i
    have he : openSeed H f x j = openSeed H column x j ^ 2 := by
      unfold openSeed
      split <;> simp [f, *]
    change ‖sign (a.2 j) * openSeed H f x j‖ = (sign (a.2 j) * openSeed H column x j) ^ 2
    rw [he, Real.norm_eq_abs, abs_mul, sign_abs, one_mul, abs_of_nonneg (sq_nonneg _),
      mul_pow, sign_sq, one_mul]
  have hRadius : MemLp (fun p : Space => radiusSq (extend (openSeed H column) (crd p))) 2 μ[G] := by
    simpa only [radiusSq, Fin.sum_univ_three, Pi.add_def] using ((hSq 0).add (hSq 1)).add (hSq 2)
  exact hRadius.integrable_sq

private theorem first_sheet_mem {p : Plane} (hp : p ∈ T) :
    crd ((sheet).symm p) ∈ ThinPartCoordinateChambers.chamber := by
  have hp' : p ∈ (sheet).target := by rwa [ThinPartPromotedSheets.charts_target]
  change (sheet).symm p ∈ ThinPartCoordinateChambers.sourceChamber crd
  rw [← NativeChamberFirstSheet.preimage_chamber]
  change NativeChamberFirstSheet.piF ((sheet).symm p) ∈ T
  rw [ThinPartPromotedSheets.charts_projection firstInclusion firstInclusion_openEmbedding
    NativeChamberFirstSheet.piF NativeChamberFirstSheet.piF_sheet 0 _ ((sheet).map_target hp'),
    (sheet).right_inv hp']
  exact hp

set_option maxHeartbeats 1200000 in
theorem integral_eq (G : Geometry) {N : Normalization}
    (F : BiholomorphicComparison (octagonQuotient N)) (e : ℍ ≃ᵢ ℍ)
    (H : reflectedRegion ≃ₜ (sheet).source)
    (hH : ∀ z : reflectedRegion, (H z : Space) = point G F (e z)) {c : ℝ} (hc : 3 ≤ c)
    (he : e = 1 ∨ e = R2EOctagonBelyiSide.Action.rotation ^ 4)
    {ζ₀ : ℂ} (hζ₀ : ζ₀ ∈ chamber)
    (hStart : KYInverseSchwarzRows.squareInverse c ∘ coordinate G F e =ᶠ[𝓝 ζ₀] fun w : ℂ => w ^ 2) :
    (∫ p, rawF2 H p ∂μ[G]) =
      tensorIntegral (fun p : Plane => (f2C c p.1 p.2).re) 0 1 0 1 := by
  have hcPos : 0 < c := (by norm_num : (0 : ℝ) < 3).trans_le hc
  letI := LocalMaximalityModelMetric.bundle (gC := G.metric)
  refine KYNativeZTotalQuadrature.total_integral G F e hcPos
    (KYNativeZInverseSquare.on_square G F e c he H hH hζ₀ hStart)
    (rawF2 H) (rawF2_integrable G H) (fun p _ => ?_) (fun a => ?_)
    (fun p : Plane => (f2C c p.1 p.2).re) (fun p hp => ?_)
    (KYNativeZNineValueContinuity.continuousOn_rows hc).1
  · simp only [rawF2, coordinates_deck]
  · obtain ⟨D, hD, hμ⟩ := NativeChamberLabels.realized G a
    exact ⟨D, hD, hμ, fun p _ => by rw [rawF2, hD, folded_radiusSq_motion]; rfl⟩
  · have hq : p.1 ∈ Ioo (0 : ℝ) 1 := hp.1
    have ht : p.2 ∈ Ioo (0 : ℝ) 1 := hp.2
    have hq' := Ioo_subset_Icc_self hq
    have ht' := Ioo_subset_Icc_self ht
    have hT : coords (branch p.1 p.2) ∈ T := by
      rw [← KYNativeZRecordPoint.recordPoint_readout hq ht]
      exact mem_image_of_mem _ (ThinPartGnomonicChamber.chamberPoint_bijOn.1
        (KYNativeZRecordPoint.recordPoint_mem hq ht))
    have hSeed := KYNativeZMassSeed.seed_readout G F e H hH hcPos hq ht he hζ₀ hStart
    have hz := (KYNativeZDiskUniform.disk_norm_le hc hq' ht').trans_lt (by norm_num : (11 / 12 : ℝ) < 1)
    let z := disk c p.1 p.2
    let D := KYNativeZArea.density c p.1 p.2
    let A := diskTrial (translate z) ^ 2 + diskTrial (translate (turn z)) ^ 2 + diskTrial z ^ 2
    let B := radiusSq (column (KleinDiskCoframe.diskToKlein z))
    have hMass := KYNativeZMassColumns.mass_eq_column_sum c p hz
    change 96 * D * A / 3 = 32 * D * B at hMass
    have hWeighted : D * A = D * B := by linarith only [hMass]
    have hTrace := congrArg Complex.re (valueRows_real hc hq' ht' 0).1
    change (f2C c p.1 p.2).re = (((96 * D * A ^ 2 : ℝ) : ℂ)).re at hTrace
    rw [Complex.ofReal_re] at hTrace
    change 96 * (D * rawF2 H ((sheet).symm (coords (branch p.1 p.2)))) =
      (f2C c p.1 p.2).re
    rw [rawF2,
      NativeTrialFoldedMoments.extend_eq_on_open_chamber _ (first_sheet_mem hT), hSeed, hTrace]
    change 96 * (D * B ^ 2) = 96 * D * A ^ 2
    linear_combination -96 * (A + B) * hWeighted

end Bolza.KYBall.KYNativeZF2Native

#print axioms Bolza.KYBall.KYNativeZF2Native.folded_radiusSq_motion
#print axioms Bolza.KYBall.KYNativeZF2Native.integral_eq
