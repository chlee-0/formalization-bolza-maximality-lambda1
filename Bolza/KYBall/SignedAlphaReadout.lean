/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.SignedAlphaCyclic
import Bolza.KYBall.TrialCertificate.SquareFubini
import Bolza.NativeConeChamberPartition
import Bolza.NativeChamberRecordDensity

/-! The signed α integral on the native surface, on the first sheet, and in
the unit square, with the trial-specific identifications explicit.

The quadrature expression `-2 Re(iηₖ Rfᵢ Rfⱼ)` uses full coframe derivatives. `hChart`
relates this density and the octagon chart Jacobian to the native
half-gradient expression. The gnomonic chart used for the first-sheet
trial has a different point map on the same square.
`hRaw` relates the scalar before division by `m² n` to this exact square
integral. The outward enclosure for that quotient remains a premise of
`SignedBoundsNative.splitting_of_octagon_enclosure`.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Bolza.KYBall.SignedAlphaReadout

open Bundle GluedCurve MeasureTheory Set WPNativeBolzaEvaluation
open scoped BigOperators ContDiff Manifold UpperHalfPlane
open BoundCertificate.NativeVariation
open GeneratorTransport (Generator)

attribute [local instance] T3AxialBaseline.sourcePseudoMetric
  T3AxialBaseline.sourceCharts T3AxialBaseline.sourceManifold

variable {G : Geometry} {A : ThinPartAmbientL2.Cover G.group G.disjoint}

local notation "μ" => BolzaSpectralInput.nativeVolume G
local notation "Plane" => ThinPartFermi.Plane
local notation "T" => ThinPartRealModel.coordinates '' ThinPartChamberTopology.domain
local notation "chamber" => ThinPartCoordinateChambers.sourceChamber SphereGeneratorAction.coordinates
local notation "sq" => TrialCertificate.SquareChart.square

local notation "sheet" => ThinPartPromotedSheets.charts NativeChamberFirstSheet.firstInclusion
  NativeChamberFirstSheet.firstInclusion_openEmbedding 0

/-- The octagon coordinates carried to the first-sheet stereographic chamber.
The point map sends the square to the Klein point
`(√χ r, χ √χ r t)` and reads its stereographic coordinate on the first sheet. -/
structure OctagonChart where
  point : Plane → Plane
  differential : Plane → Plane →L[ℝ] Plane
  hasFDeriv : ∀ x ∈ sq, HasFDerivWithinAt point (differential x) sq x
  injectiveOn : InjOn point sq
  image_eq : point '' sq = T

/-- Euclidean Jacobian into the first-sheet stereographic coordinates. -/
def OctagonChart.jacobian (chart : OctagonChart) (x : Plane) : ℝ :=
  |LinearMap.det (chart.differential x).toLinearMap|

/-- The signed α integrand on the square, before dividing by `m² n`.
`eta` and `Rf` are the unnormalized field and full disk coframe derivatives
at the Klein point `(√χ r, χ √χ r t)`, in `(X,Y,Z)` order. -/
def squareDensity (eta Rf : Plane → Fin 3 → ℂ) (x : Plane) : ℝ :=
  let χ := Real.sqrt 2 - 1
  let d := 1 - (Real.sqrt χ * x.1) ^ 2 - (χ * Real.sqrt χ * x.1 * x.2) ^ 2
  (96 * χ ^ 2 * x.1 / (d * Real.sqrt d)) *
    ((1 / 3) * ∑ i : Fin 3, -2 * (Complex.I * eta x (i + 2) * Rf x i * Rf x (i + 1)).re)

private theorem integral_48 (F : Space → ℝ) (hF : Integrable F μ)
    (hLabels : ∀ g : ThinPartCoordinateChambers.Label, ∃ D : Space ≃ᵐ Space,
      (∀ p, SphereGeneratorAction.coordinates (D p) =
        ThinPartCoordinateChambers.motion g (SphereGeneratorAction.coordinates p)) ∧
      MeasurePreserving D μ μ ∧ (fun p => F (D p)) =ᵐ[μ] F) :
    (∫ p, F p ∂μ) = 48 * ∫ p in chamber, F p ∂μ := by
  classical
  choose D hD hPres hInv using hLabels
  have hPiece (g : ThinPartCoordinateChambers.Label) :
      (∫ p in chamber, F ((D g).symm p) ∂μ) = ∫ p in chamber, F p ∂μ := by
    have hPull := (MeasurePreserving.symm (D g) (hPres g)).quasiMeasurePreserving.ae_eq_comp (hInv g)
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae hPull] with p hp
    change F (D g ((D g).symm p)) = F ((D g).symm p) at hp
    simpa only [MeasurableEquiv.apply_symm_apply] using hp.symm
  have hPartition : (∫ p, F p ∂μ) =
      ∑ g : ThinPartCoordinateChambers.Label, ∫ p in chamber, F ((D g).symm p) ∂μ :=
    NativeConeChamberPartition.chamber_integrals_of_lifts G D hD hPres F hF
  rw [hPartition]
  simp only [hPiece, Finset.sum_const, Finset.card_univ, ThinPartCoordinateChambers.label_card,
    nsmul_eq_mul, Nat.cast_ofNat]

private def planarDensity (H : ℂ → ℍ) (F : Space → ℝ) (z : Plane) : ℝ :=
  96 * (ThinPartUniformizingCoefficient.coefficient H z * F ((sheet).symm z))

private theorem planar_eq_square (chart : OctagonChart) (H : ℂ → ℍ)
    (F : Space → ℝ) (eta Rf : Plane → Fin 3 → ℂ)
    (hWorker : IntegrableOn (squareDensity eta Rf) sq)
    (hDensity : ∀ x ∈ sq, chart.jacobian x * planarDensity H F (chart.point x) =
      squareDensity eta Rf x) :
    (∫ z in T, planarDensity H F z) =
      TrialCertificate.ChartIntegrands.squareIntegral (fun r t => squareDensity eta Rf (r, t)) := by
  have hSet : MeasurableSet sq := measurableSet_Ioo.prod measurableSet_Ioo
  rw [← chart.image_eq]
  have hSub := integral_image_eq_integral_abs_det_fderiv_smul ((volume : Measure ℝ).prod volume)
    hSet chart.hasFDeriv chart.injectiveOn (planarDensity H F)
  change (∫ z in chart.point '' sq, planarDensity H F z) =
    ∫ x in sq, chart.jacobian x * planarDensity H F (chart.point x) at hSub
  exact hSub.trans ((setIntegral_congr_fun hSet hDensity).trans
    (TrialCertificate.SquareFubini.square_integral_eq_iterated _ hWorker))

/-- Supplies `hreadout` for the signed α enclosure. The weak trial symmetry,
the all-label and two-sheet laws of its density representative, the
pointwise chart comparison, and the raw quadrature attachment are explicit. -/
theorem rawAlpha_eq_native (n rawAlpha : ℝ) (f : Fin 3 → Reference.H1 G A)
    (F : Space → ℝ) (eta Rf : Plane → Fin 3 → ℂ) (chart : OctagonChart)
    (hS : ∀ᵐ p ∂μ, Inputs.S G p ≤ 2 * (0.378 : ℝ) ^ 2)
    (hcycle : ∀ i, (fun p => Reference.value G A (f i) (Generator.cycle.homeomorph p))
      =ᵐ[μ] (Reference.value G A (f (i + 2)) : Space → ℝ))
    (hF : SignedAlphaCyclic.density n f =ᵐ[μ] F)
    (hLabels : ∀ g : ThinPartCoordinateChambers.Label, ∃ D : Space ≃ᵐ Space,
      (∀ p, SphereGeneratorAction.coordinates (D p) =
        ThinPartCoordinateChambers.motion g (SphereGeneratorAction.coordinates p)) ∧
      MeasurePreserving D μ μ ∧ (fun p => F (D p)) =ᵐ[μ] F)
    (hDeck : ∀ z ∈ T, F (NativeChamberSheetBudgets.hyperellipticDiffeo ((sheet).symm z)) =
      F ((sheet).symm z))
    (hWorker : IntegrableOn (squareDensity eta Rf) sq)
    (hChart : ∀ x ∈ sq, let z := chart.point x
      chart.jacobian x *
        (96 * (NativeChamberRecordDensity.gramDensity G z * F ((sheet).symm z))) =
        squareDensity eta Rf x)
    (hRaw : rawAlpha =
      TrialCertificate.ChartIntegrands.squareIntegral (fun r t => squareDensity eta Rf (r, t))) :
    rawAlpha = q1 (G := G) (A := A) (n • BoundCertificate.Beltrami.splittingDirection G) (f 0) (f 1) := by
  have hi : Integrable F μ := (SignedAlphaCyclic.density_integrable n f hS).congr hF
  obtain ⟨H, _, hAnalytic, hLift, hSheet⟩ :=
    NativeChamberFirstSheet.first_sheet_signed_integral G F hi hDeck
  have hNativeSheet : (∫ p in chamber, F p ∂μ) =
      2 * ∫ z in T, ThinPartUniformizingCoefficient.coefficient H z * F ((sheet).symm z) := hSheet
  have hDensity : ∀ x ∈ sq, chart.jacobian x * planarDensity H F (chart.point x) =
      squareDensity eta Rf x := by
    intro x hx
    have hp : chart.point x ∈ T := chart.image_eq ▸ Set.mem_image_of_mem chart.point hx
    have he := NativeChamberRecordDensity.branch_coefficient G H hAnalytic hLift (chart.point x) hp
    simpa only [planarDensity, ← he] using hChart x hx
  calc
    rawAlpha = TrialCertificate.ChartIntegrands.squareIntegral
        (fun r t => squareDensity eta Rf (r, t)) := hRaw
    _ = ∫ z in T, planarDensity H F z :=
      (planar_eq_square chart H F eta Rf hWorker hDensity).symm
    _ = 48 * ∫ p in chamber, F p ∂μ := by
      rw [hNativeSheet]
      simp only [planarDensity, integral_const_mul] <;> ring
    _ = ∫ p, F p ∂μ := (integral_48 F hi hLabels).symm
    _ = ∫ p, SignedAlphaCyclic.density n f p ∂μ := (integral_congr_ae hF).symm
    _ = _ := SignedAlphaCyclic.integral_density_eq_entry n f hS hcycle

end Bolza.KYBall.SignedAlphaReadout
