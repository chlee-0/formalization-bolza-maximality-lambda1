/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.NativeTrialChamberCount
import Bolza.NativeChamberFirstSheet

/-! Count the actual first-sheet triangles for the squared trial moment. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Bolza.KYBall.NativeTrialFirstSheetCount

open Bundle GluedCurve MeasureTheory Set
open scoped BigOperators ContDiff Manifold UpperHalfPlane
open ThinPartCoordinateChambers (Label motion sourceChamber)
open WPNativeBolzaEvaluation (Geometry)
open ThinPartUniformizingCoefficient (planeLift coefficient)
open NativeChamberFirstSheet (firstInclusion firstInclusion_openEmbedding)

attribute [local instance] T3AxialBaseline.sourcePseudoMetric
  T3AxialBaseline.sourceCharts T3AxialBaseline.sourceManifold

local notation "crd" => SphereGeneratorAction.coordinates
local notation "dom" => ThinPartChamberTopology.domain
local notation "T" => ThinPartRealModel.coordinates '' dom
local notation "sheet" => ThinPartPromotedSheets.charts firstInclusion firstInclusion_openEmbedding 0
local notation "μ[" G "]" => BolzaSpectralInput.nativeVolume G
local notation "CC" => 𝓘(ℂ, ℂ)

variable (G : Geometry)

/-- Each selected native component has factor 32 against the sum of the
three first-sheet components. The same label and deck laws apply to
both the squared trial and the squared shifted load. -/
theorem component_integral (D : Label → Space ≃ᵐ Space)
    (hD : ∀ g p, crd (D g p) = motion g (crd p))
    (hm : ∀ g, MeasurePreserving (D g) μ[G] μ[G])
    (f : Fin 3 → Space → ℝ) (i : Fin 3)
    (hf : ∀ j, Integrable (f j) μ[G])
    (hCov : ∀ g : Label,
      (fun p => f i ((D g).symm p)) =ᵐ[(μ[G]).restrict (sourceChamber crd)]
        f (g.1.symm i))
    (hDeck : ∀ p ∈ T, ∀ j, f j (NativeChamberSheetBudgets.hyperellipticDiffeo ((sheet).symm p)) =
      f j ((sheet).symm p)) :
    ∃ H : ℂ → ℍ, InjOn H dom ∧ (∀ z ∈ dom, ContMDiffAt CC CC ω H z) ∧
      (∀ p ∈ T, G.projection (planeLift H p) = (sheet).symm p) ∧
      (∫ y, f i y ∂μ[G]) =
        32 * ∫ p in T, coefficient H p * ∑ j : Fin 3, f j ((sheet).symm p) := by
  letI := LocalMaximalityModelMetric.bundle (gC := G.metric)
  let F (y : Space) := ∑ j : Fin 3, f j y
  have hF : Integrable F μ[G] := integrable_finsetSum _ (fun j _ => hf j)
  have hFDeck (p : ThinPartFermi.Plane) (hp : p ∈ T) :
      F (NativeChamberSheetBudgets.hyperellipticDiffeo ((sheet).symm p)) =
        F ((sheet).symm p) :=
    Finset.sum_congr rfl (fun j _ => hDeck p hp j)
  obtain ⟨H, hInj, hAnalytic, hLift, hInt⟩ := NativeChamberFirstSheet.first_sheet_signed_integral G F hF hFDeck
  refine ⟨H, hInj, hAnalytic, hLift, ?_⟩
  have hNative : (∫ y in sourceChamber crd, F y ∂μ[G]) =
      2 * ∫ p in T, coefficient H p * F ((sheet).symm p) := hInt
  have hSum : (∫ y in sourceChamber crd, F y ∂μ[G]) =
      ∑ j : Fin 3, ∫ y in sourceChamber crd, f j y ∂μ[G] :=
    integral_finsetSum _ (fun j _ => (hf j).integrableOn)
  calc
    _ = 16 * ∑ j : Fin 3, ∫ y in sourceChamber crd, f j y ∂μ[G] :=
      NativeTrialChamberCount.component_integral G D hD hm f i (hf i) hCov
    _ = 16 * (∫ y in sourceChamber crd, F y ∂μ[G]) := by rw [hSum]
    _ = _ := by rw [hNative]; unfold F; ring

end Bolza.KYBall.NativeTrialFirstSheetCount

#print axioms Bolza.KYBall.NativeTrialFirstSheetCount.component_integral
