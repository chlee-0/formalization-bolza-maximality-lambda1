/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.KYNativeZSGLabels
import Bolza.KYBall.KYNativeZNativeRU2
import Bolza.KYBall.KYNativeZRU2Algebra

/-! The native RU2 gradient average under signed chamber actions. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Bolza.KYBall.KYNativeZRU2Symmetry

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
open KYNativeZNativeRU2 (ru2Density)
open KYNativeZSGLabels (gradientSquare_const_mul)
open KYNativeZRU2Algebra (cycle_sum_perm)
open private coordinates_deck from Bolza.KYBall.NativeTrialFoldedMoments
open private coordinates_unit from Bolza.KYBall.NativeMarkedClosedChamber

attribute [local instance] T3AxialBaseline.sourcePseudoMetric
  T3AxialBaseline.sourceCharts T3AxialBaseline.sourceManifold

local notation "P" => 𝓘(ℝ, ThinPartFermi.Plane)
local notation "IR" => 𝓘(ℝ, ℝ)
local notation "IC" => 𝓘(ℝ, ℂ)
local notation "crd" => SphereGeneratorAction.coordinates
local notation "deck" => NativeChamberSheetBudgets.hyperellipticDiffeo
local notation "μ[" G "]" => BolzaSpectralInput.nativeVolume G

private theorem shifted_cycle (q : Fin 3 → Fin 3 → ℝ) :
    (∑ i : Fin 3, q (i + 1 + 1) (i + 2 + 1)) = ∑ i : Fin 3, q (i + 1) (i + 2) := by
  simp only [Fin.sum_univ_three]
  change q 2 0 + q 0 1 + q 1 2 = q 1 2 + q 2 0 + q 0 1
  ring

/-- The corrector-gradient average is invariant under an isometry that permutes the squared columns. -/
theorem density_of_iso (G : Geometry) {N : Normalization}
    (F : BiholomorphicComparison (octagonQuotient N)) (hc : CenterMark F)
    (hm : MidpointMark F) (D : Space ≃ₜ Space) (σ : Equiv.Perm (Fin 3))
    (hColumns : ∀ i p, trial G F hc hm i (D p) ^ 2 = trial G F hc hm (σ i) p ^ 2)
    (hDiff : ContMDiff P P ∞ D) (hDiffInv : ContMDiff P P ∞ D.symm)
    (hIso : letI := LocalMaximalityModelMetric.bundle (gC := G.metric)
      ∀ p (v w : TangentSpace P p),
        @inner ℝ (TangentSpace P (D p)) _ (mfderiv P P D p v) (mfderiv P P D p w) =
          @inner ℝ (TangentSpace P p) _ v w)
    (p : Space) : ru2Density G F hc hm (D p) = ru2Density G F hc hm p := by
  let f (i j : Fin 3) (y : Space) :=
    trial G F hc hm i y ^ 2 - trial G F hc hm j y ^ 2
  have hf (i j : Fin 3) : ContMDiff P IR 1 (f i j) :=
    ((NativeMarkedTrialAdmission.contMDiff_trial G F hc hm i).pow 2).sub
      ((NativeMarkedTrialAdmission.contMDiff_trial G F hc hm j).pow 2)
  let q (i j : Fin 3) := gradientSquare G (f i j) p
  have hSym (i j : Fin 3) : q i j = q j i := by
    have h : f i j = fun y => (-1 : ℝ) * f j i y := by
      funext y
      simp only [f]
      ring
    change gradientSquare G (f i j) p = gradientSquare G (f j i) p
    rw [h, gradientSquare_const_mul G _ (hf j i)]
    ring
  have hDiag (i : Fin 3) : q i i = 0 := by
    have h : f i i = fun _ => 0 := by funext y; exact sub_self _
    change gradientSquare G (f i i) p = 0
    rw [h]
    simpa only [zero_mul, zero_pow (by decide : 2 ≠ 0)] using
      gradientSquare_const_mul G (fun _ => 0) contMDiff_const 0 p
  have hMove (i j : Fin 3) : gradientSquare G (f i j) (D p) = q (σ i) (σ j) := by
    have h : f i j ∘ D = f (σ i) (σ j) := by
      funext y
      exact congrArg₂ (· - ·) (hColumns i y) (hColumns j y)
    rw [← gradientSquare_comp G D hDiff hDiffInv hIso _ (hf i j), h]
  change (∑ i : Fin 3, gradientSquare G (f (i + 1 + 1) (i + 2 + 1)) (D p)) / 3 =
    (∑ i : Fin 3, q (i + 1 + 1) (i + 2 + 1)) / 3
  simp only [hMove]
  rw [shifted_cycle (fun i j => q (σ i) (σ j)), shifted_cycle q,
    cycle_sum_perm q hSym hDiag σ]

/-- The hyperelliptic sheet swap fixes every squared trial column. -/
theorem density_deck (G : Geometry) {N : Normalization}
    (F : BiholomorphicComparison (octagonQuotient N)) (hc : CenterMark F)
    (hm : MidpointMark F) (p : Space) :
    ru2Density G F hc hm (NativeChamberSheetBudgets.hyperellipticDiffeo p) =
      ru2Density G F hc hm p := by
  let D := ThinPartHolomorphicSource.realDiffeomorph G.projection
    (T3NativeWPCover.covering G) (T3NativeWPCover.surjective G)
    (T3NativeWPCover.complex_localDiffeo G) G.localDiffeo deck
  refine density_of_iso G F hc hm D.toHomeomorph (Equiv.refl _) ?_
    (D.contMDiff.of_le le_top) (D.symm.contMDiff.of_le le_top) (T3NativeWPCover.metric G deck) p
  intro i y
  change trial G F hc hm i (deck y) ^ 2 = trial G F hc hm i y ^ 2
  simp only [trial, coordinates_deck]

/-- Realized native chamber labels preserve the RU2 density and the native volume. -/
theorem density_labels (G : Geometry) {N : Normalization}
    (F : BiholomorphicComparison (octagonQuotient N)) (hc : CenterMark F)
    (hm : MidpointMark F) (g : Label) :
    ∃ D : Space ≃ₜ Space, (∀ p, crd (D p) = motion g (crd p)) ∧
      MeasurePreserving (D : Space → Space) μ[G] μ[G] ∧
      ∀ p, ru2Density G F hc hm (D p) = ru2Density G F hc hm p := by
  let S : Set Label := {a | ∃ D : Space ≃ₜ Space, (∀ p, crd (D p) = motion a (crd p)) ∧
    MeasurePreserving (D : Space → Space) μ[G] μ[G] ∧
    ∀ p, ru2Density G F hc hm (D p) = ru2Density G F hc hm p}
  have generator (a : Label) (D : Space ≃ₜ Space)
      (hD : ∀ p, crd (D p) = motion a (crd p))
      (hμ : MeasurePreserving (D : Space → Space) μ[G] μ[G])
      (hDiff : ContMDiff P P ∞ D) (hDiffInv : ContMDiff P P ∞ D.symm)
      (hIso : letI := LocalMaximalityModelMetric.bundle (gC := G.metric)
        ∀ p (u v : TangentSpace P p),
          @inner ℝ (TangentSpace P (D p)) _ (mfderiv P P D p u) (mfderiv P P D p v) =
            @inner ℝ (TangentSpace P p) _ u v) : a ∈ S :=
    ⟨D, hD, hμ, density_of_iso G F hc hm D a.1 (fun i p => by
      unfold trial
      rw [hD, OctagonTrialFold.extend_motion (closedSeed_boundaryValues G F hc hm) (coordinates_unit p),
        motion_apply, mul_pow, sign_sq, one_mul]) hDiff hDiffInv hIso⟩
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

end Bolza.KYBall.KYNativeZRU2Symmetry

#print axioms Bolza.KYBall.KYNativeZRU2Symmetry.density_of_iso
#print axioms Bolza.KYBall.KYNativeZRU2Symmetry.density_deck
#print axioms Bolza.KYBall.KYNativeZRU2Symmetry.density_labels
