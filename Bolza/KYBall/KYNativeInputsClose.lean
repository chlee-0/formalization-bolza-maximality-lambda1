/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Batteries.Tactic.OpenPrivate
import Bolza.KYBall.AreaNormalizationReference
import Bolza.KYBall.CoordinateTop
import Bolza.KYBall.EnergyFrame
import Bolza.KYBall.FirstEnclosureClose
import Bolza.KYBall.HLineTrial
import Bolza.KYBall.JoinTrialGram
import Bolza.KYBall.KYNativeZAlphaNative
import Bolza.KYBall.KYNativeZFieldCap
import Bolza.KYBall.KYNativeZPhysicalMassScale
import Bolza.KYBall.KYNativeZRU2Bound
import Bolza.KYBall.KYNativeZSGBound
import Bolza.KYBall.NativeFrameRemainingBounds
import Bolza.KYBall.NativeMarkedErrorFrame
import Bolza.KYBall.MarkedTraceEnclosure
import Bolza.SpectralTrace.WitnessRotationGap

/-! The KY bounds on the positively aligned marked eigenframe using the
checked sums and the native mixed row. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false

namespace Bolza.KYBall.KYNativeInputsClose

open GluedCurve Set Filter Topology MeasureTheory
open scoped UpperHalfPlane BigOperators Manifold ContDiff
open WPNativeBolzaEvaluation (Geometry S_B)
open R2EOctagonBelyiSide.NormalizedMap (Normalization octagonQuotient)
open R2FMetricTransport.Base (BiholomorphicComparison)
open OctagonMarkedInterior (point)
open OctagonTriangleInteriors (reflectedRegion)
open NativeMarkedClosedChamber (CenterMark MidpointMark)
open NativeMarkedInverseContinuation (chamber coordinate)
open NativeMarkedTrialC1 (trial)
open NativeChamberFirstSheet (firstInclusion firstInclusion_openEmbedding)
open KYInverseSchwarzRows (squareInverse)
open MarkedFrameTypes (markedGeometry)
open BoundCertificate.NativeVariation (column q1)
open NativeFrameRemainingBounds (trialCorrector TrialRows)
open private lqual_of_inputs_and_oddness from Bolza.KYBall.CoordinateTop
open private energy_symm from Bolza.KYBall.FirstEnclosureClose
open private mass_symmetric from Bolza.KYBall.JoinTrialGram
open private mass_eq_norm_sq from Bolza.KYBall.HLineTrial
open private mass_of_rep from Bolza.KYBall.NativeFrameRemainingBounds

attribute [local instance] T3AxialBaseline.sourcePseudoMetric
  T3AxialBaseline.sourceCharts T3AxialBaseline.sourceManifold

local notation "PM" => 𝓘(ℝ, ThinPartFermi.Plane)
local notation "RM" => 𝓘(ℝ, ℝ)
local notation "sheet" => ThinPartPromotedSheets.charts firstInclusion firstInclusion_openEmbedding 0
local notation "crd" => SphereGeneratorAction.coordinates
local notation "μ[" G "]" => BolzaSpectralInput.nativeVolume G

/-- A unit column near a unit eigenvector: its energy is at most the eigenvalue plus the energy of the error. -/
theorem energy_le_of_near {V : Type*} [AddCommGroup V] [Module ℝ V] (E M : LinearMap.BilinForm ℝ V)
    (hE : ∀ u v, E u v = E v u) (hM : ∀ u v, M u v = M v u) (hM₀ : ∀ u, 0 ≤ M u u) {lam : ℝ} (hLam : 0 ≤ lam) {p h : V}
    (hEig : ∀ v, E p v = lam * M p v) (hp : M p p = 1) (hh : M h h = 1) :
    E h h ≤ lam + E (h - p) (h - p) := by
  have h₁ : E (h - p) (h - p) = E h h - 2 * (lam * M p h) + lam := by
    simp only [map_sub, LinearMap.sub_apply]
    rw [hE h p, hEig h, hEig p, hp]; ring
  have h₂ : 0 ≤ 1 - 2 * M p h + 1 := by
    have h₀ := hM₀ (h - p)
    simp only [map_sub, LinearMap.sub_apply] at h₀
    rw [hM h p, hp, hh] at h₀; linarith only [h₀]
  have h₃ := mul_nonneg hLam (by linarith only [h₂] : 0 ≤ 1 - M p h)
  linarith only [h₁, h₃]

section Column

variable {G : Geometry} {A : ThinPartAmbientL2.Cover G.group G.disjoint}

/-- The energy premise of `Splitting.splitting_of_trial_interval` from the unit mass and the frame error. -/
theorem trial_energy_le (P : Inputs.Frame G A) (h : Reference.H1 G A) (i : Fin 3) (hUnit : Reference.mass G A h h = 1)
    (hD : Reference.energy G A (h - column P i) (h - column P i) ≤ (7 / 100000000 : ℝ) ^ 2) : Reference.energy G A h h ≤ 4 := by
  have hp : Reference.mass G A (column P i) (column P i) = 1 := by
    rw [mass_eq_norm_sq G A, show ‖Reference.value G A (column P i)‖ = 1 from P.ortho.1 i, one_pow]
  have h₁ := energy_le_of_near (Reference.energy G A) (Reference.mass G A) (energy_symm G A) (mass_symmetric G A)
    (fun u => by rw [mass_eq_norm_sq G A]; exact sq_nonneg _) (FirstEnclosureClose.first_pos G A).le
    (fun v => EnergyFrame.eigen_eq P i v) hp hUnit
  have h₂ := NativeMarkedTrialUpper.first_upper G A
  exact h₁.trans ((add_le_add h₂ hD).trans (by norm_num))

end Column

/-- The native bound of the row Q1 in the form of `KYNativeZRU2Bound.energy_bound_of_sums`: the first variation at each axis field,
between the unit trial column and its corrector. The scale `a` is positive, because the entry has degree three in the trial. -/
def MixedRow (G : Geometry) (A : ThinPartAmbientL2.Cover G.group G.disjoint) {N : Normalization}
    (F : BiholomorphicComparison (octagonQuotient N)) (hc : CenterMark F) (hm : MidpointMark F) : Prop :=
  ∀ (e : ℍ ≃ᵢ ℍ) (_ : ∀ z, crd (point G F (e z)) = crd (point G F z)) (H : reflectedRegion ≃ₜ (sheet).source)
    (_ : ∀ z : reflectedRegion, (H z : Space) = point G F (e z)) (_ : e = 1 ∨ e = R2EOctagonBelyiSide.Action.rotation ^ 4)
    (c : ℝ) (ζ₀ : ℂ) (_ : ζ₀ ∈ chamber) (_ : squareInverse c ∘ coordinate G F e =ᶠ[𝓝 ζ₀] fun w : ℂ => w ^ 2)
    (_ : KYNativeZNineSums.Scale c) (_ : KYNativeZNineClose.SevenSums c)
    (_ : ∀ᵐ p ∂μ[G], Inputs.S G p ≤ 2 * (0.378 : ℝ) ^ 2)
    (u : Fin 3 → Reference.H1 G A) (_ : ∀ i, ∀ᵐ p ∂μ[G], Reference.value G A (u i) p = trial G F hc hm (i + 1) p)
    (a : ℝ) (_ : 0 < a) (_ : ∀ i : Fin 3, (∫ p, (a * trial G F hc hm (i + 1) p) ^ 2 ∂μ[G]) = 1)
    (ha : ∀ j : Fin 3, ContMDiff PM RM 1 (fun p => a * trial G F hc hm (j + 1) p)) (i : Fin 3),
    1.8541 < q1 (G := G) (A := A) (Inputs.mu G i) (a • u i) (trialCorrector (fun j p => a * trial G F hc hm (j + 1) p) ha i)

/-- **All eight KY bounds on one native eigenframe**, from `S_B`, the seven checked sums and the row Q1. The frame is the positively aligned
projection of the literal trial, thus the signs of `splitting` and `mixed` belong to the same frame. -/
theorem bounds_of_sums (A : ThinPartAmbientL2.Cover markedGeometry.group markedGeometry.disjoint) (hS : S_B) {N : Normalization}
    (F : BiholomorphicComparison (octagonQuotient N)) (hc : CenterMark F) (hm : MidpointMark F)
    (hSums : ∀ c, KYNativeZNineSums.Scale c → KYNativeZNineClose.SevenSums c) (hMixed : MixedRow markedGeometry A F hc hm) :
    Inputs.KYInputs markedGeometry A := by
  have gap := SpectralTrace.WitnessRotationGap.native_gap markedGeometry A
  have hOdd := NativeMarkedErrorFrame.antipodal_odd_on_first_of_comparison_of_gap A gap F hc hm
  obtain ⟨P, a, h, ha₀, hErr⟩ :=
    NativeMarkedErrorFrame.exists_frame_with_comparison_errors_of_gap A gap F hc hm hOdd
  obtain ⟨e, he, hCoord, H, hH⟩ := OctagonFirstSheetFromMarks.exists_developing_homeomorph markedGeometry F hc hm
  obtain ⟨c, hScale, ζ₀, hζ₀, hStart⟩ := KYNativeZPhysicalMassScale.exists_start markedGeometry F e hc hm he H hH
  have hSum := hSums c hScale
  have hCap := KYNativeZFieldCap.cap_ae F e hS hScale (KYNativeZInverseSquare.on_square markedGeometry F e c he H hH hζ₀ hStart)
  let t : Fin 3 → Space → ℝ := fun i p => a * trial markedGeometry F hc hm (i + 1) p
  have hRep (i : Fin 3) : t i =ᵐ[μ[markedGeometry]] (Reference.value markedGeometry A (h i) : Space → ℝ) := (hErr i).1
  have hMass (i : Fin 3) : Reference.mass markedGeometry A (h i) (h i) = 1 := (hErr i).2.1
  have hM (i : Fin 3) : Reference.mass markedGeometry A (h i - column P i) (h i - column P i) ≤ (25 / 1000000000 : ℝ) ^ 2 := (hErr i).2.2.1
  have hD (i : Fin 3) : Reference.energy markedGeometry A (h i - column P i) (h i - column P i) ≤ (7 / 100000000 : ℝ) ^ 2 := (hErr i).2.2.2.1
  have hUnit (i : Fin 3) : (∫ p, (a * trial markedGeometry F hc hm (i + 1) p) ^ 2 ∂μ[markedGeometry]) = 1 :=
    (mass_of_rep (h i) (t i) (hRep i).symm).symm.trans (hMass i)
  -- the columns before the scale
  let u : Fin 3 → Reference.H1 markedGeometry A := fun i => a⁻¹ • h i
  have hau : (fun i => a • u i) = h := funext fun i => smul_inv_smul₀ ha₀.ne' (h i)
  have hu (i : Fin 3) : ∀ᵐ p ∂μ[markedGeometry], Reference.value markedGeometry A (u i) p = trial markedGeometry F hc hm (i + 1) p := by
    filter_upwards [Lp.coeFn_smul a⁻¹ (Reference.value markedGeometry A (h i)), hRep i] with p h₁ h₂
    change (a⁻¹ • Reference.value markedGeometry A (h i) : Lp ℝ 2 μ[markedGeometry]) p = _
    rw [h₁, Pi.smul_apply, smul_eq_mul, ← h₂]
    exact inv_mul_cancel_left₀ ha₀.ne' _
  have ht (j : Fin 3) : ContMDiff PM RM 1 (t j) :=
    (contDiff_const.mul contDiff_id : ContDiff ℝ 1 (fun x : ℝ => a * x)).contMDiff.comp (NativeMarkedTrialAdmission.contMDiff_trial markedGeometry F hc hm (j + 1))
  have hLower : (15 : ℝ) / 4 ≤ BolzaSpectralInput.lambdaB markedGeometry A :=
    (show (15 : ℝ) / 4 ≤ BolzaSpectralInput.lower by
      norm_num [BolzaSpectralInput.lower]).trans (MarkedTraceEnclosure.first_enclosure A).1
  have hArea := AreaNormalizationReference.reference_area_of_lower markedGeometry A hS hLower
  obtain ⟨hWeighted, hCentered, hCorrector⟩ := KYNativeZValueRowsNative.value_rows_of_sums markedGeometry F hc hm e hCoord H hH he hζ₀ hStart
    hUnit hS hArea hScale hSum
  have hRows : TrialRows t h ht := by
    refine ⟨?_, hWeighted, hCentered, hCorrector, fun i => ?_, fun i => ?_⟩
    · rw [← hau]
      exact KYNativeZSGBound.energy_bound_of_sums markedGeometry A F hc hm e hCoord H hH he hζ₀ hStart u hu hCap hUnit hS hScale hSum
    · exact KYNativeZRU2Bound.energy_bound_of_sums markedGeometry A F hc hm e hCoord H hH he hζ₀ hStart hUnit hScale hSum i ht
    · rw [← congrFun hau i]
      exact hMixed e hCoord H hH he c ζ₀ hζ₀ hStart hScale hSum hCap u hu a ha₀ hUnit ht i
  have hR := NativeFrameRemainingBounds.remaining_of_trial P
    (fun p => (NativeFrameTransferInputs.frame_sum_sq_bound P hOdd p).2)
    ((NativeMarkedTrialUpper.first_upper markedGeometry A).trans (by norm_num)) t h ht hRep hMass hM hD (fun i => (hErr i).2.2.2.2) hCap hRows
  have hFlip (i : Fin 3) : Reference.energy markedGeometry A (column P i - h i) (column P i - h i) ≤ (7 / 100000000 : ℝ) ^ 2 := by
    rw [← neg_sub (h i) (column P i)]
    simpa only [map_neg, LinearMap.neg_apply, neg_neg] using hD i
  have hα := BoundCertificate.Splitting.splitting_of_trial_interval P h hCap (trial_energy_le P (h 0) 0 (hMass 0) (hD 0))
    (trial_energy_le P (h 1) 1 (hMass 1) (hD 1)) (hFlip 0) (hFlip 1) (by
      rw [← hau]
      exact KYNativeZAlphaNative.alpha_interval_of_sums markedGeometry F hc hm u hu e hCoord H hH he hζ₀ hStart hCap hUnit hS hScale hSum)
  exact ⟨P, hCap, hα, hR.energy, hR.mass, hR.eigenNorm, hR.correctorMass, hR.correctorEnergy, hR.mixed⟩

/-- The marked frame input gives a common neighborhood through the same
antipodal-odd first eigenspace and the supplied family realization. -/
theorem lqual_of_sums (A : ThinPartAmbientL2.Cover markedGeometry.group markedGeometry.disjoint)
    (hS : S_B) {N : Normalization}
    (F : BiholomorphicComparison (octagonQuotient N)) (hc : CenterMark F) (hm : MidpointMark F)
    (hSums : ∀ c, KYNativeZNineSums.Scale c → KYNativeZNineClose.SevenSums c)
    (hMixed : MixedRow markedGeometry A F hc hm)
    (hFamily : ∃ R : ℝ, 0 < R ∧ LocalMaxTopComponents.FamilyRealization markedGeometry hS R) :
    LocalMaxTop.LQual markedGeometry A hS :=
  lqual_of_inputs_and_oddness A hS (bounds_of_sums A hS F hc hm hSums hMixed)
    (NativeMarkedErrorFrame.antipodal_odd_on_first_of_comparison_of_gap A
      (SpectralTrace.WitnessRotationGap.native_gap markedGeometry A) F hc hm) hFamily

end Bolza.KYBall.KYNativeInputsClose

#print axioms Bolza.KYBall.KYNativeInputsClose.energy_le_of_near
#print axioms Bolza.KYBall.KYNativeInputsClose.trial_energy_le
set_option pp.fullNames true in
#print axioms Bolza.KYBall.KYNativeInputsClose.bounds_of_sums

set_option pp.fullNames true in
#print axioms Bolza.KYBall.KYNativeInputsClose.lqual_of_sums
#print axioms Bolza.KYBall.SignedAlphaDeck.ae_eq_average
#print axioms Bolza.KYBall.SignedAlphaDeck.average_sheet
#print axioms Bolza.KYBall.SignedAlphaDeck.density_deck_ae
#print axioms Bolza.KYBall.SignedAlphaHolomorphic.density_generator
#print axioms Bolza.KYBall.SignedAlphaHolomorphic.density_quarter
#print axioms Bolza.KYBall.SignedAlphaLabels.hLabels_of_trial_laws
#print axioms Bolza.KYBall.SignedAlphaReflection.density_reflection
#print axioms Bolza.KYBall.NativeFrameTransferInputs.frame_sum_sq_bound
