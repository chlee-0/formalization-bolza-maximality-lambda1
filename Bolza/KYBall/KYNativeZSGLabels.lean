/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.KYNativeZSGSymmetry
import Bolza.NativeChamberLabels
import Bolza.NativeConeLiftComparison
import Bolza.KYBall.KYNativeZSGIntegral

/-! The 48 signed chamber actions preserve the full native SG density. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Bolza.KYBall.KYNativeZSGLabels

open Bundle Filter GluedCurve MeasureTheory GeneratorTransport
open scoped ContDiff InnerProductSpace Manifold Topology UpperHalfPlane
open WPNativeBolzaEvaluation (Geometry)
open R2EOctagonBelyiSide.NormalizedMap (Normalization octagonQuotient)
open R2FMetricTransport.Base (BiholomorphicComparison)
open NativeMarkedClosedChamber (CenterMark MidpointMark closedSeed closedSeed_boundaryValues)
open NativeMarkedTrialC1 (trial)
open NativeChamberLabels (LX LZ LR LC LQ motion_LX motion_LZ motion_LC motion_LQ)
open ThinPartCoordinateChambers (Label motion motion_apply sign sign_sq)
open KYNativeZTrialGradientEnergy (gradientSquare)
open KYNativeZSGSymmetry (gradientSquare_comp)
open KYNativeZNativeSG (sgDensity)
open private coordinates_unit from Bolza.KYBall.NativeMarkedClosedChamber

attribute [local instance] T3AxialBaseline.sourcePseudoMetric
  T3AxialBaseline.sourceCharts T3AxialBaseline.sourceManifold

local notation "P" => 𝓘(ℝ, ThinPartFermi.Plane)
local notation "IR" => 𝓘(ℝ, ℝ)
local notation "IC" => 𝓘(ℝ, ℂ)
local notation "crd" => SphereGeneratorAction.coordinates
local notation "μ[" G "]" => BolzaSpectralInput.nativeVolume G

theorem gradientSquare_const_mul (G : Geometry) (f : Space → ℝ)
    (hf : ContMDiff P IR 1 f) (a : ℝ) (p : Space) :
    gradientSquare G (fun y => a * f y) p = a ^ 2 * gradientSquare G f p := by
  letI : RiemannianBundle (fun y : Space => TangentSpace IC y) := G.metric
  letI := T3NativeH1Coefficient.metric_continuous G
  letI := LocalMaximalityModelMetric.bundle (gC := G.metric)
  letI : CompactSpace Space := CurveTopology.compact_space
  let V := ThinPartSourceSmooth.gradient G.group G.disjoint G.quotient
  let H := LocalMaximalityCurveDensityRegularity.cover_isometry G.metric G.projection
    G.localDiffeo G.pullback
  have hPair (g : Space → ℝ) (hg : ContMDiff P IR 1 g) (y : Space)
      (v : TangentSpace P y) :
      @inner ℝ (TangentSpace P y) _ (V g y) v = mfderiv P IR g y v :=
    OctagonTrialC1Admission.c1_gradient_pair G.group G.disjoint G.projection
      G.quotient G.projection_eq G.localDiffeo H g hg y v
  have ha : ContMDiff P IR 1 (fun _ : Space => a) := contMDiff_const
  have hdf := (hf.mdifferentiable (by simp) p).hasMFDerivAt
  have hda := (ha.mdifferentiable (by simp) p).hasMFDerivAt
  have hd := (hda.mul hdf).mfderiv
  have hGrad : V (fun y => a * f y) p = a • V f p := by
    apply ext_inner_right ℝ (E := TangentSpace P p)
    intro v
    change @inner ℝ (TangentSpace P p) _ (V (fun y => a * f y) p) v =
      @inner ℝ (TangentSpace P p) _ (a • V f p) v
    rw [real_inner_smul_left]
    have hProd : mfderiv P IR ((fun _ : Space => a) * f) p v = a • mfderiv P IR f p v := by
      rw [hd]
      simp [mfderiv_const, IsAddApply.add_apply, IsSMulApply.smul_apply,
        smul_eq_mul] <;> rfl
    exact (hPair _ (ha.mul hf) p v).trans
      (hProd.trans (congrArg (fun x : TangentSpace IR (f p) => a • x) (hPair f hf p v).symm))
  have hNorm (g : Space → ℝ) :
      gradientSquare G g p = @norm (TangentSpace P p) _ (V g p) ^ 2 :=
    LocalMaximalityCurveH1Coefficient.raw_norm MeasurableFrame.canonicalCover G.rho
      G.compatible G.assembled (V g) p
  rw [hNorm, hNorm, hGrad, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]

/-- A native isometry implementing a chamber label preserves the weighted SG density. -/
theorem sgDensity_of_iso (G : Geometry) {N : Normalization}
    (F : BiholomorphicComparison (octagonQuotient N)) (hc : CenterMark F)
    (hm : MidpointMark F) (c : ℝ) (g : Label) (D : Space ≃ₜ Space)
    (hD : ∀ p, crd (D p) = motion g (crd p))
    (hDiff : ContMDiff P P ∞ D) (hDiffInv : ContMDiff P P ∞ D.symm)
    (hIso : letI := LocalMaximalityModelMetric.bundle (gC := G.metric)
      ∀ p (v w : TangentSpace P p),
        @inner ℝ (TangentSpace P (D p)) _ (mfderiv P P D p v) (mfderiv P P D p w) =
          @inner ℝ (TangentSpace P p) _ v w)
    (p : Space) : sgDensity G F hc hm c (D p) = sgDensity G F hc hm c p := by
  have hColumn (i : Fin 3) : (trial G F hc hm i ∘ D) =
      fun y => sign (g.2 i) * trial G F hc hm (g.1 i) y := by
    funext y
    change trial G F hc hm i (D y) = _
    unfold trial
    rw [hD, OctagonTrialFold.extend_motion (closedSeed_boundaryValues G F hc hm) (coordinates_unit y)]
    exact motion_apply _ _ _
  have hChange (i : Fin 3) :
      gradientSquare G (trial G F hc hm i) (D p) =
        gradientSquare G (trial G F hc hm (g.1 i)) p := by
    rw [← gradientSquare_comp G D hDiff hDiffInv hIso _ (NativeMarkedTrialAdmission.contMDiff_trial G F hc hm i),
      hColumn, gradientSquare_const_mul G _ (NativeMarkedTrialAdmission.contMDiff_trial G F hc hm _),
      sign_sq, one_mul]
  have hS : Inputs.S G (D p) = Inputs.S G p := by
    obtain ⟨E, hE, hInv⟩ := SignedAlphaGlobalCap.S_label G g
    rcases NativeConeLiftComparison.coordinate_fiber (E p) (D p) ((hD p).trans (hE p).symm) with h | h
    · exact (congrArg (Inputs.S G) h).trans (hInv p)
    · rw [h, ← NativeChamberSheetBudgets.hyperellipticDiffeo_apply]
      exact (SignedAlphaGlobalCap.S_deck G (E p)).trans (hInv p)
  unfold sgDensity
  rw [hS]
  apply congrArg (fun s : ℝ =>
    Bolza.Ac0060KyNineIntegrands.Native.rawScale G c ^ 2 * Inputs.S G p * s)
  change (∑ i : Fin 3, gradientSquare G (trial G F hc hm (i + 1)) (D p)) =
    ∑ i : Fin 3, gradientSquare G (trial G F hc hm (i + 1)) p
  have hShift (y : Space) : (∑ i : Fin 3, gradientSquare G (trial G F hc hm (i + 1)) y) =
      ∑ i : Fin 3, gradientSquare G (trial G F hc hm i) y := by
    rw [Fin.sum_univ_three, Fin.sum_univ_three]
    change gradientSquare G (trial G F hc hm 1) y + gradientSquare G (trial G F hc hm 2) y +
        gradientSquare G (trial G F hc hm 0) y =
      gradientSquare G (trial G F hc hm 0) y + gradientSquare G (trial G F hc hm 1) y +
        gradientSquare G (trial G F hc hm 2) y
    ring
  rw [hShift (D p), hShift p]
  exact (Finset.sum_congr rfl (fun i _ => hChange i)).trans (Equiv.sum_comp g.1 (fun i => gradientSquare G (trial G F hc hm i) p))

/-- Realized native chamber labels preserve the SG density and the native volume. -/
theorem sgDensity_labels (G : Geometry) {N : Normalization}
    (F : BiholomorphicComparison (octagonQuotient N)) (hc : CenterMark F)
    (hm : MidpointMark F) (c : ℝ) (g : Label) :
    ∃ D : Space ≃ₜ Space, (∀ p, crd (D p) = motion g (crd p)) ∧
      MeasurePreserving (D : Space → Space) μ[G] μ[G] ∧
      ∀ p, sgDensity G F hc hm c (D p) = sgDensity G F hc hm c p := by
  let S : Set Label := {a | ∃ D : Space ≃ₜ Space, (∀ p, crd (D p) = motion a (crd p)) ∧
    MeasurePreserving (D : Space → Space) μ[G] μ[G] ∧
    ∀ p, sgDensity G F hc hm c (D p) = sgDensity G F hc hm c p}
  have generator (a : Label) (D : Space ≃ₜ Space)
      (hD : ∀ p, crd (D p) = motion a (crd p))
      (hμ : MeasurePreserving (D : Space → Space) μ[G] μ[G])
      (hDiff : ContMDiff P P ∞ D) (hDiffInv : ContMDiff P P ∞ D.symm)
      (hIso : letI := LocalMaximalityModelMetric.bundle (gC := G.metric)
        ∀ p (u v : TangentSpace P p),
          @inner ℝ (TangentSpace P (D p)) _ (mfderiv P P D p u) (mfderiv P P D p v) =
            @inner ℝ (TangentSpace P p) _ u v) : a ∈ S :=
    ⟨D, hD, hμ, sgDensity_of_iso G F hc hm c a D hD hDiff hDiffInv hIso⟩
  refine NativeChamberLabels.generate S ?_ ?_ ?_ ?_ ?_ ?_ g
  · rintro a ⟨D, hD, hμ, hSG⟩ b ⟨E, hE, hν, hSE⟩
    refine ⟨E.trans D, fun p => ?_, hμ.comp hν, fun p => (hSG (E p)).trans (hSE p)⟩
    rw [Homeomorph.trans_apply, hD, hE, NativeChamberLabels.motion_mul]
  · exact generator LX Generator.reciprocal.homeomorph
      (fun p => (SphereGeneratorAction.coordinate_matrix .reciprocal p).trans (motion_LX _).symm)
      (T3NativeTrialLaws.generator_measurePreserving G .reciprocal)
      ((T3NativeGeneratorAction.realGenerator G .reciprocal).contMDiff.of_le le_top)
      ((T3NativeGeneratorAction.realGenerator G .reciprocal).symm.contMDiff.of_le le_top)
      (T3NativeWPGenerators.metric G .reciprocal)
  · exact generator LZ Generator.negation.homeomorph
      (fun p => (SphereGeneratorAction.coordinate_matrix .negation p).trans (motion_LZ _).symm)
      (T3NativeTrialLaws.generator_measurePreserving G .negation)
      ((T3NativeGeneratorAction.realGenerator G .negation).contMDiff.of_le le_top)
      ((T3NativeGeneratorAction.realGenerator G .negation).symm.contMDiff.of_le le_top)
      (T3NativeWPGenerators.metric G .negation)
  · exact generator LR GlobalReflection.homeomorph NativeChamberLabels.reflection_coordinates
      (T3NativeReflectionAction.reflection_measurePreserving G)
      ((T3NativeWPReflection.realDiffeomorph G).contMDiff.of_le le_top)
      ((T3NativeWPReflection.realDiffeomorph G).symm.contMDiff.of_le le_top)
      (T3NativeWPReflection.metric G)
  · exact generator LC Generator.cycle.homeomorph
      (fun p => (SphereGeneratorAction.coordinate_matrix .cycle p).trans (motion_LC _).symm)
      (T3NativeTrialLaws.generator_measurePreserving G .cycle)
      ((T3NativeGeneratorAction.realGenerator G .cycle).contMDiff.of_le le_top)
      ((T3NativeGeneratorAction.realGenerator G .cycle).symm.contMDiff.of_le le_top)
      (T3NativeWPGenerators.metric G .cycle)
  · exact generator LQ GlobalQuarter.homeomorph
      (fun p => (GlobalQuarter.coordinate_law p).trans (motion_LQ _).symm)
      (T3NativeQuarter.quarter_measurePreserving G)
      ((T3NativeQuarter.realQuarter G).contMDiff.of_le le_top)
      ((T3NativeQuarter.realQuarter G).symm.contMDiff.of_le le_top)
      (T3NativeQuarter.metric G)

open OctagonTriangleInteriors (reflectedRegion)
open OctagonMarkedInterior (point)
open NativeMarkedInverseContinuation (chamber coordinate)
open NativeChamberFirstSheet (firstInclusion firstInclusion_openEmbedding)
open KYInverseSchwarzRows (squareInverse)
open Bolza.Ac0060KyNineIntegrands.Native (rawScale)
open ThinPartVertexGaussTensor (tensorIntegral)

local notation "sheet" => ThinPartPromotedSheets.charts firstInclusion firstInclusion_openEmbedding 0

/-- Quadrature computes the weighted unnormalized H¹ trial energy. -/
theorem trialEnergy_eq_native (G : Geometry) (A : ThinPartAmbientL2.Cover G.group G.disjoint)
    {N : Normalization} (F : BiholomorphicComparison (octagonQuotient N))
    (hc₀ : CenterMark F) (hm₀ : MidpointMark F) (e : ℍ ≃ᵢ ℍ)
    (hCoord : ∀ z, crd (point G F (e z)) = crd (point G F z))
    (H : reflectedRegion ≃ₜ (sheet).source)
    (hH : ∀ z : reflectedRegion, (H z : Space) = point G F (e z))
    {c : ℝ} (hc : 3 ≤ c) (he : e = 1 ∨ e = R2EOctagonBelyiSide.Action.rotation ^ 4)
    {ζ₀ : ℂ} (hζ₀ : ζ₀ ∈ chamber)
    (hStart : squareInverse c ∘ coordinate G F e =ᶠ[𝓝 ζ₀] fun w : ℂ => w ^ 2)
    (u : Fin 3 → Reference.H1 G A)
    (hu : ∀ i, ∀ᵐ p ∂μ[G], Reference.value G A (u i) p = trial G F hc₀ hm₀ (i + 1) p)
    {K : ℝ} (hCap : ∀ᵐ p ∂μ[G], Inputs.S G p ≤ K) :
    rawScale G c ^ 2 * NativeTrialEnergyTransfer.trialEnergy G A u =
      (2 / 3) * tensorIntegral
        (fun p : ThinPartFermi.Plane => (KYNativeZDerivativeChart.sg c p.1 p.2).re) 0 1 0 1 := by
  refine KYNativeZSGIntegral.trialEnergy_eq G A F hc₀ hm₀ e hCoord H hH hc he hζ₀ hStart u hu hCap
    (fun p _ => KYNativeZSGSymmetry.sgDensity_deck G F hc₀ hm₀ c ((sheet).symm p)) ?_
  intro g
  obtain ⟨D, hD, hμ, hInv⟩ := sgDensity_labels G F hc₀ hm₀ c g
  exact ⟨D, hD, hμ, fun p _ => hInv p⟩

end Bolza.KYBall.KYNativeZSGLabels

#print axioms Bolza.KYBall.KYNativeZSGLabels.gradientSquare_const_mul
#print axioms Bolza.KYBall.KYNativeZSGLabels.sgDensity_of_iso
#print axioms Bolza.KYBall.KYNativeZSGLabels.sgDensity_labels
#print axioms Bolza.KYBall.KYNativeZSGLabels.trialEnergy_eq_native
