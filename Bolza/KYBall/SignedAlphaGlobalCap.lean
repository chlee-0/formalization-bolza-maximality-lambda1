/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.AreaResponseVarianceRotations
import Bolza.KYBall.MarkedFrameTypes
import Bolza.NativeDirectionCapTransfer

/-! Native transport of the KY chamber cap on the marked Bolza surface.

The transport uses the density and WP conventions, the 48 chambers with
the sheet swap, and the signed action on the harmonic directions.
The squared norms use the same native actions
as `SignedAlphaHolomorphic` and `SignedAlphaReflection`.
-/

noncomputable section
set_option autoImplicit false

namespace Bolza.KYBall.SignedAlphaGlobalCap

open GluedCurve MeasureTheory WPNativeBolzaEvaluation
open MarkedFrameTypes (markedGeometry)
open NativeChamberFirstSheet (firstInclusion firstInclusion_openEmbedding)
open NativeDirectionCapTransferBase (directionSq directionSq_eq_source)
open ThinPartCoordinateChambers (Label motion chamber regular chamber_exists regular_pull_ae)
open scoped BigOperators ContDiff Manifold

attribute [local instance] T3AxialBaseline.sourcePseudoMetric
  T3AxialBaseline.sourceCharts T3AxialBaseline.sourceManifold

local notation "crd" => SphereGeneratorAction.coordinates
local notation "firstSheet" => ThinPartPromotedSheets.charts firstInclusion
  firstInclusion_openEmbedding 0
local notation "deck" => NativeChamberSheetBudgets.hyperellipticDiffeo

/-- The KY sum of squares uses a common WP scale on the three transported directions. -/
theorem S_eq_scaled_direction_trace (G : Geometry) (p : Space) :
    Inputs.S G p = HarmonicBasis.scale G ^ 2 * ∑ i : Fin 3, directionSq G i p := by
  unfold Inputs.S HarmonicBasis.scale
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi : T3Corrector.dt i ^ 2 = 1 := by
    fin_cases i <;> norm_num [T3Corrector.dt]
  rw [AreaResponseVarianceRotations.axis_normalization, norm_smul, Real.norm_eq_abs,
    mul_pow, sq_abs, mul_pow, hi, mul_one, directionSq_eq_source]

/-- For each chamber label, the same lift gives the coordinate motion and preserves the KY sum. -/
theorem S_label (G : Geometry) (g : Label) :
    ∃ D : Space ≃ₜ Space, (∀ p, crd (D p) = motion g (crd p)) ∧
      ∀ p, Inputs.S G (D p) = Inputs.S G p := by
  obtain ⟨D, σ, hD, hσ⟩ := NativeDirectionCapTransfer.realized_direction_sq G g
  refine ⟨D, hD, fun p => ?_⟩
  rw [S_eq_scaled_direction_trace G (D p), S_eq_scaled_direction_trace G p]
  apply congrArg (fun s : ℝ => HarmonicBasis.scale G ^ 2 * s)
  exact (Finset.sum_congr rfl (fun i _ => hσ i p)).trans
    (Equiv.sum_comp σ (fun i => directionSq G i p))

/-- The hyperelliptic involution preserves the KY sum between the sheets. -/
theorem S_deck (G : Geometry) (p : Space) : Inputs.S G (deck p) = Inputs.S G p := by
  rw [S_eq_scaled_direction_trace G (deck p), S_eq_scaled_direction_trace G p]
  apply congrArg (fun s : ℝ => HarmonicBasis.scale G ^ 2 * s)
  exact Finset.sum_congr rfl (fun i _ => NativeDirectionCapTransferGenerators.deck_sq G i p)

/-- Sorting the coordinates, then using the sheet swap if needed, preserves the KY sum. -/
theorem S_eq_first_sheet_of_regular (G : Geometry) (p : Space) (hp : crd p ∈ regular) :
    ∃ q ∈ (firstSheet).source, Inputs.S G p = Inputs.S G q := by
  obtain ⟨g, hg⟩ := chamber_exists (crd p) hp
  obtain ⟨D, hD, hS⟩ := S_label G g
  have hChamber : D p ∈ ThinPartCoordinateChambers.sourceChamber crd := by
    change crd (D p) ∈ chamber
    rwa [hD p]
  obtain ⟨w, hw, hSheet⟩ := NativeDirectionCapTransferSheets.chamber_sheet (D p) hChamber
  have hTarget : ThinPartGnomonicJacobian.point w ∈ (firstSheet).target := by
    rw [ThinPartPromotedSheets.charts_target, ← ThinPartGnomonicJacobian.point_image]
    exact ⟨w, hw, rfl⟩
  refine ⟨_, (firstSheet).map_target hTarget, (hS p).symm.trans ?_⟩
  rcases hSheet with h | h
  · exact congrArg (Inputs.S G) h
  · exact (congrArg (Inputs.S G) h).trans (S_deck G _)

private theorem regular_ae_native (G : Geometry) :
    ∀ᵐ p ∂BolzaSpectralInput.nativeVolume G, crd p ∈ regular := by
  letI := LocalMaximalityModelMetric.bundle (gC := G.metric)
  obtain ⟨h0, hp, hn⟩ := NativeChamberWalls.coordinate_walls_null G
  change ∀ᵐ p ∂ThinPartSourceVolume.metricVolume G.group G.disjoint G.quotient, crd p ∈ regular
  exact regular_pull_ae _ crd h0 hp hn

/-- The supplied pointwise physical cap on the open first sheet gives the cap
for the native volume of the same marked surface. -/
theorem cap_ae_of_first_sheet
    (hChamber : ∀ p ∈ (firstSheet).source,
      Inputs.S markedGeometry p ≤ 2 * (0.378 : ℝ) ^ 2) :
    ∀ᵐ p ∂BolzaSpectralInput.nativeVolume markedGeometry,
      Inputs.S markedGeometry p ≤ 2 * (0.378 : ℝ) ^ 2 := by
  filter_upwards [regular_ae_native markedGeometry] with p hp
  obtain ⟨q, hq, hS⟩ := S_eq_first_sheet_of_regular markedGeometry p hp
  exact hS.le.trans (hChamber q hq)

end Bolza.KYBall.SignedAlphaGlobalCap
