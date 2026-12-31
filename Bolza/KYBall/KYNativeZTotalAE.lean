/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Batteries.Tactic.OpenPrivate
import Bolza.KYBall.KYNativeZIntegral
import Bolza.KYBall.KYNativeZDensityContinuity
import Bolza.KYBall.SignedAlphaDeck
import Bolza.KYBall.SignedAlphaReadout

/-! Weighted square pullback and total native integration for almost-everywhere
symmetry laws. The sheet average gives a pointwise sheet-invariant representative. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.KYBall.KYNativeZTotalAE

open GluedCurve MeasureTheory Set Filter
open scoped UpperHalfPlane
open WPNativeBolzaEvaluation (Geometry)
open R2EOctagonBelyiSide.NormalizedMap (Normalization octagonQuotient)
open R2FMetricTransport.Base (BiholomorphicComparison)
open NativeChamberFirstSheet (firstInclusion firstInclusion_openEmbedding)
open ThinPartRealModel (coordinates)
open TrialCertificate.SquareChart (square)
open KYNativeZIntegral (MarkedInverseOnSquare pullback signed_integral)
open KYNativeZChart (branch)
open KYNativeZArea (density)
open ThinPartVertexGaussTensor (tensorIntegral)
open SignedAlphaDeck (average average_sheet)
open private integral_48 from Bolza.KYBall.SignedAlphaReadout
open private branch_continuous from Bolza.KYBall.KYNativeZDensityContinuity

attribute [local instance] T3AxialBaseline.sourcePseudoMetric
  T3AxialBaseline.sourceCharts T3AxialBaseline.sourceManifold

local notation "Plane" => ThinPartFermi.Plane
local notation "T" => coordinates '' ThinPartChamberTopology.domain
local notation "sheet" => ThinPartPromotedSheets.charts firstInclusion firstInclusion_openEmbedding 0
local notation "Label" => ThinPartCoordinateChambers.Label
local notation "crd" => SphereGeneratorAction.coordinates
local notation "deck" => NativeChamberSheetBudgets.hyperellipticDiffeo
local notation "μ[" G "]" => BolzaSpectralInput.nativeVolume G

theorem deck_deck (p : Space) : deck (deck p) = p := by
  rw [NativeChamberSheetBudgets.hyperellipticDiffeo_apply, NativeChamberSheetBudgets.hyperellipticDiffeo_apply]
  exact GlobalReciprocal.fourth p

/-- The sheet swap keeps the native volume, as the square of the reciprocal generator. -/
theorem deck_preserving (G : Geometry) : MeasurePreserving (fun p : Space => deck p) μ[G] μ[G] := by
  have h := T3NativeTrialLaws.generator_measurePreserving G .reciprocal
  have hEq : (fun p : Space => deck p) =
      (GeneratorTransport.Generator.reciprocal.homeomorph : Space → Space) ∘ GeneratorTransport.Generator.reciprocal.homeomorph :=
    funext fun p => NativeChamberSheetBudgets.hyperellipticDiffeo_apply p
  rw [hEq]
  exact h.comp h

/-- The point of the first sheet over the square point. -/
theorem branch_mem {x : Plane} (hx : x ∈ square) : coordinates (branch x.1 x.2) ∈ T := by
  rw [← KYNativeZRecordPoint.recordPoint_readout hx.1 hx.2]
  exact mem_image_of_mem _ (ThinPartGnomonicChamber.chamberPoint_bijOn.1 (KYNativeZRecordPoint.recordPoint_mem hx.1 hx.2))

theorem sheet_continuousOn : ContinuousOn (fun x : Plane => (sheet).symm (coordinates (branch x.1 x.2))) square := by
  refine (sheet).continuousOn_symm.comp (coordinates.continuous.comp branch_continuous).continuousOn (fun x hx => ?_)
  rw [ThinPartPromotedSheets.charts_target]
  exact branch_mem hx

/-- Densities that agree almost everywhere have equal weighted pullbacks
almost everywhere on the square. -/
theorem pullback_congr_ae (G : Geometry) {N : Normalization} (F : BiholomorphicComparison (octagonQuotient N)) (e : ℍ ≃ᵢ ℍ)
    {c : ℝ} (hc : 3 ≤ c) (hGerm : MarkedInverseOnSquare G F e c) {f h : Space → ℝ} (hfh : f =ᵐ[μ[G]] h) :
    pullback c f =ᵐ[volume.restrict square] pullback c h := by
  let Z := toMeasurable μ[G] {p | f p ≠ h p}
  have hZ : MeasurableSet Z := measurableSet_toMeasurable _ _
  have hZ₀ : μ[G] Z = 0 := (measure_toMeasurable _).trans (ae_iff.mp hfh)
  have hDeck := deck_preserving G
  let W := Z ∪ (fun p : Space => deck p) ⁻¹' Z
  have hW : MeasurableSet W := hZ.union (hDeck.measurable hZ)
  have hW₀ : μ[G] W = 0 := measure_union_null hZ₀ (hDeck.quasiMeasurePreserving.preimage_null hZ₀)
  let b : Space → ℝ := W.indicator (fun _ => 1)
  have hb : Measurable b := measurable_const.indicator hW
  have hb₀ : b =ᵐ[μ[G]] 0 := indicator_meas_zero hW₀
  have hbSheet (p : Space) : b (deck p) = b p := by
    have hMem : deck p ∈ W ↔ p ∈ W := by
      change (deck p ∈ Z ∨ deck (deck p) ∈ Z) ↔ (p ∈ Z ∨ deck p ∈ Z)
      rw [deck_deck, or_comm]
    by_cases hp : p ∈ W
    · exact (indicator_of_mem (hMem.mpr hp) (fun _ => (1 : ℝ))).trans (indicator_of_mem hp (fun _ => (1 : ℝ))).symm
    · exact (indicator_of_notMem (fun h' => hp (hMem.mp h')) _).trans (indicator_of_notMem hp (fun _ => (1 : ℝ))).symm
  have hb₁ (p : Space) : 0 ≤ b p ∧ b p ≤ 1 :=
    ⟨indicator_nonneg (fun _ _ => zero_le_one) p, indicator_le_self' (fun _ _ => zero_le_one) p⟩
  have hSq : MeasurableSet square := (isOpen_Ioo.prod isOpen_Ioo).measurableSet
  have hD₀ (x : Plane) (hx : x ∈ square) : 0 ≤ density c x.1 x.2 := by
    have hq : 0 ≤ x.1 := hx.1.1.le
    have hc₀ : 0 ≤ c := (by norm_num : (0 : ℝ) ≤ 3).trans hc
    unfold density KYNativeZChart.length
    positivity
  have hD : IntegrableOn (fun x : Plane => density c x.1 x.2) square :=
    ((KYNativeZDensityContinuity.density_continuousOn hc).integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  have hPoint : AEMeasurable (fun x : Plane => b ((sheet).symm (coordinates (branch x.1 x.2)))) (volume.restrict square) :=
    hb.comp_aemeasurable (sheet_continuousOn.aemeasurable hSq)
  have hInt : IntegrableOn (pullback c b) square := by
    refine Integrable.mono' hD (hD.aestronglyMeasurable.mul hPoint.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem hSq] with x hx
    rw [pullback, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hD₀ x hx) (hb₁ _).1)]
    exact mul_le_of_le_one_right (hD₀ x hx) (hb₁ _).2
  have hZero : ∫ x in square, pullback c b x = 0 := by
    have h2 := signed_integral G F e ((by norm_num : (0 : ℝ) < 3).trans_le hc) hGerm b
      ((integrable_zero _ _ _).congr hb₀.symm) (fun p _ => hbSheet _)
    rw [integral_congr_ae (ae_restrict_of_ae hb₀)] at h2
    simp only [Pi.zero_apply, integral_zero] at h2
    linarith
  have hNonneg : 0 ≤ᵐ[volume.restrict square] pullback c b := by
    filter_upwards [ae_restrict_mem hSq] with x hx
    exact mul_nonneg (hD₀ x hx) (hb₁ _).1
  filter_upwards [(integral_eq_zero_iff_of_nonneg_ae hNonneg hInt).mp hZero] with x hx
  rcases mul_eq_zero.mp hx with h0 | h0
  · simp only [pullback, h0, zero_mul]
  · have hNot : (sheet).symm (coordinates (branch x.1 x.2)) ∉ W := fun hMem => by
      exact one_ne_zero ((indicator_of_mem hMem (fun _ => (1 : ℝ))).symm.trans h0)
    have hEq : f ((sheet).symm (coordinates (branch x.1 x.2))) = h ((sheet).symm (coordinates (branch x.1 x.2))) :=
      not_not.mp fun hNe => hNot (Or.inl (subset_toMeasurable _ _ hNe))
    simp only [pullback, hEq]

/-- **The total native integral when the sheet law and the label laws hold almost everywhere.** -/
theorem total_integral_ae (G : Geometry) {N : Normalization} (F : BiholomorphicComparison (octagonQuotient N)) (e : ℍ ≃ᵢ ℍ)
    {c : ℝ} (hc : 3 ≤ c) (hGerm : MarkedInverseOnSquare G F e c) (f : Space → ℝ) (hf : Integrable f μ[G])
    (hDeck : (fun p => f (deck p)) =ᵐ[μ[G]] f)
    (hLabels : ∀ a : Label, ∃ D : Space ≃ᵐ Space, (∀ p, crd (D p) = ThinPartCoordinateChambers.motion a (crd p)) ∧
      MeasurePreserving D μ[G] μ[G] ∧ (fun p => f (D p)) =ᵐ[μ[G]] f)
    (g : Plane → ℝ) (hEq : EqOn (fun x => 96 * pullback c f x) g square)
    (hg : ContinuousOn g (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)) :
    (∫ y, f y ∂μ[G]) = tensorIntegral g 0 1 0 1 := by
  have hAvg : f =ᵐ[μ[G]] average f := SignedAlphaDeck.ae_eq_average f (by simpa only [NativeChamberSheetBudgets.hyperellipticDiffeo_apply] using hDeck)
  have hSq : MeasurableSet square := (isOpen_Ioo.prod isOpen_Ioo).measurableSet
  have hOn : IntegrableOn g square := (hg.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
    (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  rw [integral_48 f hf hLabels, integral_congr_ae (ae_restrict_of_ae hAvg),
    signed_integral G F e ((by norm_num : (0 : ℝ) < 3).trans_le hc) hGerm (average f) (hf.congr hAvg) (fun p _ => average_sheet f _),
    ← integral_congr_ae (pullback_congr_ae G F e hc hGerm hAvg), ← mul_assoc, show (48 : ℝ) * 2 = 96 by norm_num,
    ← integral_const_mul, setIntegral_congr_fun hSq hEq, TrialCertificate.SquareFubini.square_integral_eq_iterated _ hOn] <;> rfl

end Bolza.KYBall.KYNativeZTotalAE

#print axioms Bolza.KYBall.KYNativeZTotalAE.deck_preserving
#print axioms Bolza.KYBall.KYNativeZTotalAE.pullback_congr_ae
#print axioms Bolza.KYBall.KYNativeZTotalAE.total_integral_ae
