/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Batteries.Tactic.OpenPrivate
import Bolza.KYBall.KYNativeZQ1Transport
import Bolza.KYBall.KYNativeZAlphaNative

/-! The five marked symmetries preserve the real mixed trial density. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false

namespace Bolza.KYBall.KYNativeZQ1Symmetry

open GluedCurve MeasureTheory
open scoped BigOperators ContDiff Manifold
open WPNativeBolzaEvaluation (Geometry)
open R2EOctagonBelyiSide.NormalizedMap (Normalization octagonQuotient)
open R2FMetricTransport.Base (BiholomorphicComparison)
open NativeMarkedClosedChamber (CenterMark MidpointMark)
open NativeMarkedTrialC1 (trial)
open GeneratorTransport (Generator)
open NativeTraceCovariance (axes)
open IntegralMixedTransport (Rotation axis_scaled)
open NativeFrameRemainingBounds (trialCorrector)
open KYNativeZQ1Transport (summand)
open private axis_transport from Bolza.KYBall.IntegralMixedTransport
open private generator_order quarter_order from Bolza.KYBall.SignedAlphaLabels

attribute [local instance] T3AxialBaseline.sourcePseudoMetric
  T3AxialBaseline.sourceCharts T3AxialBaseline.sourceManifold

local notation "P" => 𝓘(ℝ, ThinPartFermi.Plane)
local notation "IR" => 𝓘(ℝ, ℝ)
local notation "μ[" G "]" => BolzaSpectralInput.nativeVolume G

section Abstract

variable {G : Geometry} {A : ThinPartAmbientL2.Cover G.group G.disjoint}

local notation "V" => Reference.H1 G A
local notation "val" => Reference.value G A
local notation "d" => BoundCertificate.NativeVariation.coefficient (G := G) (A := A)

/-- A simultaneous signed permutation of the trial, corrector and field
transports each weak summand to its permuted index. -/
theorem transport (t : Fin 3 → Space → ℝ) (ht : ∀ j, ContMDiff P IR 1 (t j))
    (u : Fin 3 → V) (hu : ∀ i, ∀ᵐ p ∂μ[G], val (u i) p = t i p)
    (ch : FormPullback.Change μ[G]) (R : V →ₗ[ℝ] V) (φ : Space → Space)
    (hφ : MeasurePreserving φ μ[G] μ[G]) (hMap : ∀ p, ch.map p = φ p)
    (hVal : ∀ v, (val (R v) : Space → ℝ) =ᵐ[μ[G]] fun p => val v (φ p))
    (hGrad : ∀ D : V →ₗ[ℝ] (Space → ℂ), (∀ v, D v =ᵐ[μ[G]] d v) →
      ∀ v, D (R v) =ᵐ[μ[G]] ch.covector (D v))
    (σ : Equiv.Perm (Fin 3)) (s b : Fin 3 → ℝ) (reverse : Bool)
    (hs : ∀ j, s j ^ 2 = 1)
    (hTrial : ∀ j p, t j (φ p) = s j * t (σ j) p)
    (hOrder : ∀ i,
      σ (i + 1) = σ i + (if reverse then 2 else 1) ∧
      σ (i + 2) = σ i + (if reverse then 1 else 2))
    (hSign : ∀ i, b i * s i * (if reverse then -1 else 1) = 1)
    (hField : ∀ i, ch.beltrami (Inputs.mu G i) =ᵐ[μ[G]] b i • Inputs.mu G (σ i))
    (i : Fin 3) :
    (fun p => summand (Inputs.mu G) u (trialCorrector t ht) i (φ p)) =ᵐ[μ[G]]
      summand (Inputs.mu G) u (trialCorrector t ht) (σ i) := by
  have hU (j : Fin 3) : (fun p => val (u j) (φ p)) =ᵐ[μ[G]]
      fun p => s j * val (u (σ j)) p := by
    filter_upwards [hφ.quasiMeasurePreserving.ae (hu j), hu (σ j)] with p hp hq
    rw [hp, hq, hTrial]
  have hW := KYNativeZQ1Transport.corrector_value_perm (A := A) t ht hφ σ s hs hTrial reverse hOrder
  have hCovU := SignedAlphaDensityTransport.covectors ch φ R hVal hGrad u σ s hU
  have hCovW := SignedAlphaDensityTransport.covectors ch φ R hVal hGrad (trialCorrector t ht) σ _ hW
  filter_upwards [KYNativeZQ1Transport.summand_transport ch (Inputs.mu G) u (trialCorrector t ht)
    σ (b i) (s i) (if reverse then -1 else 1) i (hSign i) (hField i) (hCovU i) (hCovW i)] with p hp
  rwa [hMap p] at hp

/-- Reflections conjugate the field and the half-gradients. The real-axis
field takes the same sign as its trial column. -/
theorem reflection_field (ch : FormPullback.Change μ[G])
    (hB : ∀ i, ch.beltrami (GeneratorTransport.sourceSelected MeasurableFrame.canonicalCover G.rho i) =
      (GlobalReflection.sign i : ℂ) •
        GeneratorTransport.sourceSelected MeasurableFrame.canonicalCover G.rho i)
    (i : Fin 3) :
    ch.beltrami (Inputs.mu G i) = GlobalReflection.sign i • Inputs.mu G i := by
  let ν := GeneratorTransport.sourceSelected MeasurableFrame.canonicalCover G.rho i
  let r := HarmonicBasis.scale G * T3Corrector.dt i
  calc
    _ = ch.beltrami (r • ν) := congrArg ch.beltrami (axis_scaled G i)
    _ = r • ch.beltrami ν := ChangeComp.beltrami_smul ch r ν
    _ = r • (GlobalReflection.sign i • ν) := by
      rw [show ch.beltrami ν = _ from hB i, CharacterPremiseLaws.smul_ofReal]
    _ = _ := by
      rw [axis_scaled G i]
      change r • (GlobalReflection.sign i • ν) = GlobalReflection.sign i • (r • ν)
      rw [smul_smul, smul_smul, mul_comm]

end Abstract

section Marked

variable (G : Geometry) {N : Normalization} (F : BiholomorphicComparison (octagonQuotient N))
variable (hc : CenterMark F) (hm : MidpointMark F)
variable {A : ThinPartAmbientL2.Cover G.group G.disjoint} (u : Fin 3 → Reference.H1 G A)
variable (hu : ∀ j : Fin 3, (Reference.value G A (u j) : Space → ℝ) =ᵐ[μ[G]]
  trial G F hc hm (j + 1))

local notation "t" => fun j : Fin 3 => trial G F hc hm (j + 1)
local notation "ht" => fun j : Fin 3 => NativeMarkedTrialAdmission.contMDiff_trial G F hc hm (j + 1)
local notation "f" => fun j : Fin 3 => summand (Inputs.mu G) u
  (trialCorrector (G := G) (A := A) t ht) j

include hu

/-- The reciprocal, negation, and cycle preserve the summands in the
permuted axes. Only the cycle changes their order. -/
theorem along_generator (g : Generator) (i : Fin 3) :
    (fun p => f i (g.homeomorph p)) =ᵐ[μ[G]] f (axes g i) := by
  obtain ⟨R, ch, hVal, _, _, hMap, _, hGrad, hB⟩ :=
    GeneratorBeltramiAction.generator_beltrami_change G A g
  have hPerm (j : Fin 3) : (SignedAlphaHolomorphic.rotation g).perm j = axes g j := by
    cases g <;> fin_cases j <;> rfl
  have hDir (j : Fin 3) : (SignedAlphaHolomorphic.rotation g).directionSign j = (SignedAlphaHolomorphic.rotation g).sign j := by
    cases g <;> simp [SignedAlphaHolomorphic.rotation, Rotation.directionSign, Rotation.det]
  have hAxis := axis_transport (G := G) (SignedAlphaHolomorphic.rotation g) ch g.sign (fun j => by
    cases g <;> fin_cases j <;>
      norm_num [SignedAlphaHolomorphic.rotation, Rotation.perm, Rotation.directionSign, Rotation.det, Rotation.sign,
        Generator.sign, Octahedral.charX, Octahedral.charZ, T3Corrector.dt]) (fun j => by
    simpa only [hPerm, NativeTraceCovariance.axes_index] using hB j)
  refine transport (G := G) (A := A) t ht u hu ch R g.homeomorph (T3NativeTrialLaws.generator_measurePreserving G g)
    hMap hVal hGrad (axes g) (SignedAlphaHolomorphic.rotation g).sign (SignedAlphaHolomorphic.rotation g).sign false ?_ ?_ ?_ ?_ ?_ i
  · intro j
    cases g <;> fin_cases j <;> norm_num [SignedAlphaHolomorphic.rotation, Rotation.sign]
  · intro j p
    rw [NativeMarkedTrialSector.trial_generator, (generator_order g j).1, (generator_order g j).2]
  · intro j
    cases g <;> fin_cases j <;> exact ⟨rfl, rfl⟩
  · intro j
    cases g <;> fin_cases j <;> norm_num [SignedAlphaHolomorphic.rotation, Rotation.sign]
  · intro j
    simpa only [hDir, hPerm] using hAxis j

theorem along_quarter (i : Fin 3) :
    (fun p => f i (GlobalQuarter.homeomorph p)) =ᵐ[μ[G]] f (Equiv.swap 0 1 i) := by
  obtain ⟨R, ch, hMap, _, hVal, hB, hGrad⟩ := NativeQuarterH1Change.quarter_h1_change G A
  have hPerm (j : Fin 3) : Rotation.quarter.perm j = Equiv.swap 0 1 j := by fin_cases j <;> decide
  have hAxis := axis_transport (G := G) .quarter ch NativeQuarterSource.sourceSign (fun j => by
    fin_cases j <;> norm_num [Rotation.perm, Rotation.directionSign, Rotation.det, Rotation.sign,
      NativeQuarterSource.sourceSign, T3Corrector.dt]) hB
  refine transport (G := G) (A := A) t ht u hu ch R GlobalQuarter.homeomorph (T3NativeQuarter.quarter_measurePreserving G)
    hMap hVal hGrad (Equiv.swap 0 1) Rotation.quarter.sign Rotation.quarter.directionSign true
    ?_ ?_ ?_ ?_ ?_ i
  · intro j
    fin_cases j <;> norm_num [Rotation.sign]
  · intro j p
    rw [NativeMarkedTrialSector.trial_quarter, (quarter_order j).1, (quarter_order j).2]
  · intro j
    fin_cases j <;> decide
  · intro j
    fin_cases j <;> norm_num [Rotation.directionSign, Rotation.det, Rotation.sign]
  · intro j
    simpa only [hPerm] using hAxis j

theorem along_reflection (i : Fin 3) :
    (fun p => f i (GlobalReflection.homeomorph p)) =ᵐ[μ[G]] f i := by
  obtain ⟨R, ch, hVal, _, _, _, hMap, _, hGrad, hB, _⟩ :=
    ReflectionBeltramiAction.reflection_beltrami_change G A
  refine transport (G := G) (A := A) t ht u hu ch R GlobalReflection.homeomorph
    (T3NativeReflectionAction.reflection_measurePreserving G) hMap hVal hGrad
    (Equiv.refl _) GlobalReflection.sign GlobalReflection.sign false ?_
    (KYNativeZAlphaNative.trial_reflection G F hc hm) ?_ ?_ ?_ i
  · intro j
    fin_cases j <;> norm_num [GlobalReflection.sign]
  · exact fun j => ⟨rfl, rfl⟩
  · intro j
    fin_cases j <;> norm_num [GlobalReflection.sign]
  · exact fun j => Filter.EventuallyEq.of_eq (reflection_field (G := G) ch hB j)

end Marked

end Bolza.KYBall.KYNativeZQ1Symmetry

#print axioms Bolza.KYBall.KYNativeZQ1Symmetry.transport
#print axioms Bolza.KYBall.KYNativeZQ1Symmetry.reflection_field

#print axioms Bolza.KYBall.KYNativeZQ1Symmetry.along_generator
#print axioms Bolza.KYBall.KYNativeZQ1Symmetry.along_quarter
#print axioms Bolza.KYBall.KYNativeZQ1Symmetry.along_reflection
