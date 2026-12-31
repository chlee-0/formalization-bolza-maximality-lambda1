/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.OctagonTrialFold
import Bolza.KYBall.NativeTrialFirstSheetCount

/-! Native squared integrals of folded chamber functions. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Bolza.KYBall.NativeTrialFoldedMoments

open GluedCurve MeasureTheory Set
open scoped ContDiff Manifold UpperHalfPlane
open ThinPartCoordinateChambers (V Label chamber chamber_unique motion sign sign_sq sourceChamber)
open OctagonTrialFold (extend normalize_exists normalized_unique closedChamber)
open WPNativeBolzaEvaluation (Geometry)

attribute [local instance] T3AxialBaseline.sourcePseudoMetric
  T3AxialBaseline.sourceCharts T3AxialBaseline.sourceManifold

local notation "crd" => SphereGeneratorAction.coordinates
local notation "deck" => NativeChamberSheetBudgets.hyperellipticDiffeo
local notation "dom" => ThinPartChamberTopology.domain
local notation "T" => ThinPartRealModel.coordinates '' dom
local notation "sheet" => ThinPartPromotedSheets.charts NativeChamberFirstSheet.firstInclusion
  NativeChamberFirstSheet.firstInclusion_openEmbedding 0
local notation "CC" => 𝓘(ℂ, ℂ)

/-- In the open chamber the chosen normalization label is forced.
This holds for trial values and for branch loads with possible jumps on the faces. -/
theorem extend_of_open_label (seed : V → V) {x : V} (g : Label)
    (hg : motion g x ∈ chamber) : extend seed x = (motion g).symm (seed (motion g x)) := by
  let k := (normalize_exists x).choose
  have hk : motion k x ∈ closedChamber := (normalize_exists x).choose_spec
  have hg' : motion g x ∈ closedChamber := ⟨fun i => (hg.1 i).le, hg.2.antitone⟩
  have hk' : motion k x ∈ chamber := (normalized_unique hg' hk) ▸ hg
  change (motion k).symm (seed (motion k x)) = _
  rw [chamber_unique x k g hk' hg]

theorem extend_eq_on_open_chamber (seed : V → V) {x : V} (hx : x ∈ chamber) :
    extend seed x = seed x := by
  let g := NativeChamberLabels.perm (Equiv.refl (Fin 3))
  have he (v : V) : motion g v = v := by
    funext i
    simp [g, NativeChamberLabels.perm, ThinPartCoordinateChambers.motion_apply,
      ThinPartCoordinateChambers.sign]
  have hg : motion g x ∈ chamber := by rwa [he]
  rw [extend_of_open_label seed g hg, he]
  apply (motion g).injective
  rw [ContinuousLinearEquiv.apply_symm_apply, he]

private theorem coordinates_deck (p : Space) : crd (deck p) = crd p := by
  have h : GlobalReciprocal.hyperelliptic p ∈
      SphereMarking.surface ⁻¹' {SphereMarking.surface p} := by
    rw [SphereMarking.surface_fiber]
    exact mem_insert_of_mem _ (mem_singleton _)
  change SphereMarking.surface (GlobalReciprocal.hyperelliptic p) ∈
      ({SphereMarking.surface p} : Set SphereMarking.Sphere) at h
  rw [NativeChamberSheetBudgets.hyperellipticDiffeo_apply]
  unfold SphereGeneratorAction.coordinates
  rw [mem_singleton_iff.mp h]

/-- A squared component of a folded seed uses the checked factor of 32.
The actual native lifts and deck law are supplied by the sphere marking. -/
theorem first_sheet_integral (G : Geometry) (seed : V → V) (i : Fin 3)
    (hInt : ∀ j : Fin 3, Integrable (fun p : Space => extend seed (crd p) j ^ 2)
      (BolzaSpectralInput.nativeVolume G)) :
    ∃ H : ℂ → ℍ, InjOn H dom ∧ (∀ z ∈ dom, ContMDiffAt CC CC ω H z) ∧
      (∀ p ∈ T, G.projection (ThinPartUniformizingCoefficient.planeLift H p) = (sheet).symm p) ∧
      (∫ p, extend seed (crd p) i ^ 2 ∂BolzaSpectralInput.nativeVolume G) =
        32 * ∫ p in T, ThinPartUniformizingCoefficient.coefficient H p *
          ∑ j : Fin 3, seed (crd ((sheet).symm p)) j ^ 2 := by
  letI := LocalMaximalityModelMetric.bundle (gC := G.metric)
  choose D hD hμ using (fun g : Label => NativeChamberLabels.realized G g)
  let F (j : Fin 3) (p : Space) : ℝ := extend seed (crd p) j ^ 2
  have hCov (g : Label) :
      (fun p => F i ((D g).symm p)) =ᵐ[(BolzaSpectralInput.nativeVolume G).restrict
        (sourceChamber crd)] F (g.1.symm i) := by
    have hM : MeasurableSet (sourceChamber crd) :=
      NativeChamberLabels.coordinates_measurable ThinPartCoordinateChambers.chamber_open.measurableSet
    filter_upwards [ae_restrict_mem hM] with p hp
    have he : motion g (crd ((D g).symm p)) = crd p := by
      rw [← hD, Homeomorph.apply_symm_apply]
    have hGood : motion g (crd ((D g).symm p)) ∈ chamber := he.symm ▸ hp
    simp only [F, extend_of_open_label seed g hGood, he, extend_eq_on_open_chamber seed hp]
    change (sign (g.2 (g.1.symm i)) * seed (crd p) (g.1.symm i)) ^ 2 = _
    rw [mul_pow, sign_sq, one_mul]
  have hDeck (p : ThinPartFermi.Plane) (_ : p ∈ T) (j : Fin 3) :
      F j (deck ((sheet).symm p)) = F j ((sheet).symm p) := by
    simp only [F, coordinates_deck]
  obtain ⟨H, hInj, hAnalytic, hLift, hEq⟩ :=
    NativeTrialFirstSheetCount.component_integral G (fun g => (D g).toMeasurableEquiv)
      hD hμ F i hInt hCov hDeck
  refine ⟨H, hInj, hAnalytic, hLift, hEq.trans ?_⟩
  congr 1
  apply setIntegral_congr_fun
  · rw [← ThinPartPromotedSheets.charts_target NativeChamberFirstSheet.firstInclusion
      NativeChamberFirstSheet.firstInclusion_openEmbedding 0]
    exact (sheet).open_target.measurableSet
  · intro p hp
    have hCh : crd ((sheet).symm p) ∈ chamber := by
      have hp' : p ∈ (sheet).target := by
        rwa [ThinPartPromotedSheets.charts_target]
      change (sheet).symm p ∈ sourceChamber crd
      rw [← NativeChamberFirstSheet.preimage_chamber]
      change NativeChamberFirstSheet.piF ((sheet).symm p) ∈ T
      rw [ThinPartPromotedSheets.charts_projection NativeChamberFirstSheet.firstInclusion
        NativeChamberFirstSheet.firstInclusion_openEmbedding NativeChamberFirstSheet.piF
        NativeChamberFirstSheet.piF_sheet 0 _ ((sheet).map_target hp'),
        (sheet).right_inv hp']
      exact hp
    simp only [F, extend_eq_on_open_chamber seed hCh]

end Bolza.KYBall.NativeTrialFoldedMoments

#print axioms Bolza.KYBall.NativeTrialFoldedMoments.extend_of_open_label
#print axioms Bolza.KYBall.NativeTrialFoldedMoments.extend_eq_on_open_chamber
#print axioms Bolza.KYBall.NativeTrialFoldedMoments.first_sheet_integral
