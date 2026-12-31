/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.KYNativeZNativeSG
import Bolza.KYBall.KYNativeZTrialGradientEnergy
import Bolza.KYBall.NativeTrialFoldedMoments
import Bolza.KYBall.SignedAlphaGlobalCap
import Bolza.LocalMaximalitySourceIsometryH1

/-! Transport of the classical trial energy density under native isometries. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Bolza.KYBall.KYNativeZSGSymmetry

open Bundle GluedCurve
open scoped ContDiff InnerProductSpace Manifold
open WPNativeBolzaEvaluation (Geometry)
open R2EOctagonBelyiSide.NormalizedMap (Normalization octagonQuotient)
open R2FMetricTransport.Base (BiholomorphicComparison)
open NativeMarkedClosedChamber (CenterMark MidpointMark)
open NativeMarkedTrialC1 (trial)
open KYNativeZTrialGradientEnergy (gradientSquare)
open LocalMaximalitySourceIsometryH1 (tfield tfield_sq)
open LocalMaximalitySourceIsometryAction (fwd_chain)
open private coordinates_deck from Bolza.KYBall.NativeTrialFoldedMoments

attribute [local instance] T3AxialBaseline.sourcePseudoMetric
  T3AxialBaseline.sourceCharts T3AxialBaseline.sourceManifold

local notation "P" => 𝓘(ℝ, ThinPartFermi.Plane)
local notation "IR" => 𝓘(ℝ, ℝ)
local notation "IC" => 𝓘(ℝ, ℂ)
local notation "deck" => NativeChamberSheetBudgets.hyperellipticDiffeo

/-- The classical gradient square pulls back under a smooth native isometry. -/
theorem gradientSquare_comp (G : Geometry) (φ : Space ≃ₜ Space)
    (hφ : ContMDiff P P ∞ φ) (hφs : ContMDiff P P ∞ φ.symm)
    (hIso : letI := LocalMaximalityModelMetric.bundle (gC := G.metric)
      ∀ p (v w : TangentSpace P p),
        @inner ℝ (TangentSpace P (φ p)) _ (mfderiv P P φ p v) (mfderiv P P φ p w) =
          @inner ℝ (TangentSpace P p) _ v w)
    (f : Space → ℝ) (hf : ContMDiff P IR 1 f) (p : Space) :
    gradientSquare G (f ∘ φ) p = gradientSquare G f (φ p) := by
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
  have hGrad : V (f ∘ φ) p = tfield φ (V f) p := by
    apply ext_inner_right ℝ (E := TangentSpace P p)
    intro v
    have hPush := fwd_chain φ hφ hφs p (V f (φ p))
    have hMetric := hIso p (tfield φ (V f) p) v
    change mfderiv P P φ p (tfield φ (V f) p) = V f (φ p) at hPush
    rw [hPush, hPair f hf] at hMetric
    rw [hPair (f ∘ φ) (hf.comp (hφ.of_le (by simp)))]
    exact (mfderiv_comp_apply_of_eq p (hf.mdifferentiable (by simp) (φ p))
      (hφ.mdifferentiable (by simp) p) rfl v).trans hMetric
  have hNorm (g : Space → ℝ) (y : Space) :
      gradientSquare G g y = @norm (TangentSpace P y) _ (V g y) ^ 2 :=
    LocalMaximalityCurveH1Coefficient.raw_norm MeasurableFrame.canonicalCover G.rho
      G.compatible G.assembled (V g) y
  rw [hNorm, hNorm, hGrad]
  exact tfield_sq φ hφ hφs hIso (V f) p

/-- The actual hyperelliptic sheet swap preserves the weighted SG density. -/
theorem sgDensity_deck (G : Geometry) {N : Normalization}
    (F : BiholomorphicComparison (octagonQuotient N)) (hc : CenterMark F)
    (hm : MidpointMark F) (c : ℝ) (p : Space) :
    KYNativeZNativeSG.sgDensity G F hc hm c (deck p) =
      KYNativeZNativeSG.sgDensity G F hc hm c p := by
  let φ := ThinPartHolomorphicSource.realDiffeomorph G.projection
    (T3NativeWPCover.covering G) (T3NativeWPCover.surjective G)
    (T3NativeWPCover.complex_localDiffeo G) G.localDiffeo deck
  have hColumn (i : Fin 3) : (trial G F hc hm (i + 1) ∘ φ.toHomeomorph) =
      trial G F hc hm (i + 1) := by
    funext y
    change trial G F hc hm (i + 1) (deck y) = _
    simp only [trial, coordinates_deck]
  have hSquare (i : Fin 3) :
      gradientSquare G (trial G F hc hm (i + 1)) p =
        gradientSquare G (trial G F hc hm (i + 1)) (deck p) := by
    have h := gradientSquare_comp G φ.toHomeomorph
      (φ.contMDiff.of_le le_top) (φ.symm.contMDiff.of_le le_top)
      (T3NativeWPCover.metric G deck) (trial G F hc hm (i + 1))
      (NativeMarkedTrialAdmission.contMDiff_trial G F hc hm (i + 1)) p
    rw [hColumn] at h
    exact h
  unfold KYNativeZNativeSG.sgDensity
  rw [SignedAlphaGlobalCap.S_deck G]
  congr 1
  exact Finset.sum_congr rfl (fun i _ => (hSquare i).symm)

end Bolza.KYBall.KYNativeZSGSymmetry

#print axioms Bolza.KYBall.KYNativeZSGSymmetry.gradientSquare_comp
#print axioms Bolza.KYBall.KYNativeZSGSymmetry.sgDensity_deck
