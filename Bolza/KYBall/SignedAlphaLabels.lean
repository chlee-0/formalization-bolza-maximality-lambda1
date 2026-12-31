/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.SignedAlphaReflection
import Bolza.KYBall.SignedAlphaHolomorphic
import Bolza.KYBall.MarkedFrameTypes
import Bolza.NativeChamberLabels

/-! The five actual generators give the `hLabels` premise of
`SignedAlphaReadout.rawAlpha_eq_native` on the marked geometry. The
trial-value laws of the octagon triple stay explicit. The construction
keeps the density law on the same word lift as its coordinate and volume
laws, as in `NativeChamberLabels.realized`. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Bolza.KYBall.SignedAlphaLabels

open GluedCurve MeasureTheory WPNativeBolzaEvaluation
open GeneratorTransport (Generator)
open NativeChamberLabels (LX LZ LR LC LQ)
open ThinPartCoordinateChambers (Label motion)
open MarkedFrameTypes (markedGeometry)

attribute [local instance] T3AxialBaseline.sourcePseudoMetric
  T3AxialBaseline.sourceCharts T3AxialBaseline.sourceManifold

local notation "G" => markedGeometry
local notation "μ" => BolzaSpectralInput.nativeVolume G
local notation "coord" => SphereGeneratorAction.coordinates

private def invariantLabel (F : Space → ℝ) (g : Label) : Prop :=
  ∃ D : Space ≃ᵐ Space, (∀ p, coord (D p) = motion g (coord p)) ∧
    MeasurePreserving D μ μ ∧ (fun p => F (D p)) =ᵐ[μ] F

private theorem invariantLabel_comp (F : Space → ℝ) {g k : Label}
    (hg : invariantLabel F g) (hk : invariantLabel F k) :
    invariantLabel F (NativeChamberLabels.mul g k) := by
  obtain ⟨D, hD, hmD, hFD⟩ := hg
  obtain ⟨E, hE, hmE, hFE⟩ := hk
  refine ⟨E.trans D, ?_, hmD.comp hmE, ?_⟩
  · intro p
    change coord (D (E p)) = _
    rw [hD, hE, NativeChamberLabels.motion_mul]
  · exact (hmE.quasiMeasurePreserving.ae_eq_comp hFD).trans hFE

private theorem generator_label {F ρ : Space → ℝ} (hF : ρ =ᵐ[μ] F) (g : Label)
    (D : Space ≃ₜ Space) (hD : ∀ p, coord (D p) = motion g (coord p))
    (hm : MeasurePreserving (D : Space → Space) μ μ) (hρ : (fun p => ρ (D p)) =ᵐ[μ] ρ) :
    invariantLabel F g :=
  ⟨D.toMeasurableEquiv, hD, hm, ((hm.quasiMeasurePreserving.ae_eq_comp hF).symm.trans hρ).trans hF⟩

/-- All 48 label witnesses for the density representative in the signed α
readout, from the three native generator laws, reflection and quarter turn. -/
theorem hLabels_of_trial_laws (A : ThinPartAmbientL2.Cover (G).group (G).disjoint)
    (n : ℝ) (f : Fin 3 → Reference.H1 G A) (F : Space → ℝ)
    (hF : SignedAlphaCyclic.density n f =ᵐ[μ] F)
    (hGen : ∀ (g : Generator) (i : Fin 3),
      (fun p => Reference.value G A (f i) (g.homeomorph p)) =ᵐ[μ]
        fun p => (SignedAlphaHolomorphic.rotation g).sign i *
          Reference.value G A (f (NativeTraceCovariance.axes g i)) p)
    (hRef : ∀ i, (fun p => Reference.value G A (f i) (GlobalReflection.homeomorph p)) =ᵐ[μ]
      fun p => GlobalReflection.sign i * Reference.value G A (f i) p)
    (hQuarter : ∀ i, (fun p => Reference.value G A (f i) (GlobalQuarter.homeomorph p)) =ᵐ[μ]
      fun p => IntegralMixedTransport.Rotation.quarter.sign i *
        Reference.value G A (f (Equiv.swap (0 : Fin 3) 1 i)) p) :
    ∀ g : Label, ∃ D : Space ≃ᵐ Space,
      (∀ p, coord (D p) = motion g (coord p)) ∧
      MeasurePreserving D μ μ ∧ (fun p => F (D p)) =ᵐ[μ] F := by
  intro g
  exact NativeChamberLabels.generate {k | invariantLabel F k}
    (fun _ hg _ hk => invariantLabel_comp F hg hk)
    (generator_label hF LX Generator.reciprocal.homeomorph
      (fun p => (SphereGeneratorAction.coordinate_matrix .reciprocal p).trans
        (NativeChamberLabels.motion_LX _).symm)
      (T3NativeTrialLaws.generator_measurePreserving G .reciprocal)
      (SignedAlphaHolomorphic.density_generator .reciprocal n f (hGen .reciprocal)))
    (generator_label hF LZ Generator.negation.homeomorph
      (fun p => (SphereGeneratorAction.coordinate_matrix .negation p).trans
        (NativeChamberLabels.motion_LZ _).symm)
      (T3NativeTrialLaws.generator_measurePreserving G .negation)
      (SignedAlphaHolomorphic.density_generator .negation n f (hGen .negation)))
    (generator_label hF LR GlobalReflection.homeomorph NativeChamberLabels.reflection_coordinates
      (T3NativeReflectionAction.reflection_measurePreserving G)
      (SignedAlphaReflection.density_reflection n f hRef))
    (generator_label hF LC Generator.cycle.homeomorph
      (fun p => (SphereGeneratorAction.coordinate_matrix .cycle p).trans
        (NativeChamberLabels.motion_LC _).symm)
      (T3NativeTrialLaws.generator_measurePreserving G .cycle)
      (SignedAlphaHolomorphic.density_generator .cycle n f (hGen .cycle)))
    (generator_label hF LQ GlobalQuarter.homeomorph
      (fun p => (GlobalQuarter.coordinate_law p).trans (NativeChamberLabels.motion_LQ _).symm)
      (T3NativeQuarter.quarter_measurePreserving G)
      (SignedAlphaHolomorphic.density_quarter n f hQuarter)) g

private theorem generator_order (g : Generator) (i : Fin 3) :
    NativeTraceCovariance.trialSign g (i + 1) = (SignedAlphaHolomorphic.rotation g).sign i ∧
    NativeTraceCovariance.axes g (i + 1) = NativeTraceCovariance.axes g i + 1 := by
  cases g <;> fin_cases i <;> constructor <;>
    norm_num [NativeTraceCovariance.trialSign, NativeTraceCovariance.axes, SphereGeneratorAction.matrix,
      Octahedral.turnX, Octahedral.turnZ, Octahedral.cycle, SignedAlphaHolomorphic.rotation,
      IntegralMixedTransport.Rotation.sign]

private theorem quarter_order (i : Fin 3) :
    NativeQuarterCovariance.frameSign (i + 1) = IntegralMixedTransport.Rotation.quarter.sign i ∧
    NativeQuarterCovariance.framePerm (i + 1) = Equiv.swap 0 1 i + 1 := by
  fin_cases i <;> constructor <;>
    norm_num [NativeQuarterCovariance.frameSign, NativeQuarterCovariance.framePerm,
      IntegralMixedTransport.Rotation.sign, Equiv.swap_apply_def]

/-- The three generators, quarter turn and reflection have a common native
instance on the reordered Temple triple. -/
theorem raw5_hLabels (A : ThinPartAmbientL2.Cover (G).group (G).disjoint) (n : ℝ) :
    let F := SignedAlphaCyclic.density n (fun i => HLineTrial.trial G A (i + 1))
    ∀ g : Label, ∃ D : Space ≃ᵐ Space,
      (∀ p, coord (D p) = motion g (coord p)) ∧
      MeasurePreserving D μ μ ∧ (fun p => F (D p)) =ᵐ[μ] F := by
  obtain ⟨hGen, hQuarter⟩ := HLineTrial.trial_covariant G A
  refine hLabels_of_trial_laws A n (fun i => HLineTrial.trial G A (i + 1)) _
    (Filter.EventuallyEq.refl _ _) ?_ SignedAlphaReflection.raw5_value_reflection ?_
  · intro g i
    obtain ⟨hSign, hIndex⟩ := generator_order g i
    have h := hGen g (i + 1)
    rw [hSign, hIndex] at h
    exact h
  · intro i
    obtain ⟨hSign, hIndex⟩ := quarter_order i
    have h := hQuarter (i + 1)
    rw [hSign, hIndex] at h
    exact h

end Bolza.KYBall.SignedAlphaLabels
