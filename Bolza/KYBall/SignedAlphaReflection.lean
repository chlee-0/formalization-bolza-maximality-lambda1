/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.SignedAlphaDensityTransport
import Bolza.KYBall.HLineTrial
import Bolza.NativeConeReflectionEntries

/-! The antiholomorphic generator in KY's signed triangle reduction.
Reflection negates the imaginary Beltrami signs. In `(X,Y,Z)` order
this gives `(-1,1,-1)` on the field and `(1,-1,1)` on the trial.
The Raw5 instance checks the frame order using the existing column laws.
The octagon trial requires its own weak H1 lift and reflection law. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Bolza.KYBall.SignedAlphaReflection

open GluedCurve MeasureTheory WPNativeBolzaEvaluation

attribute [local instance] T3AxialBaseline.sourcePseudoMetric
  T3AxialBaseline.sourceCharts T3AxialBaseline.sourceManifold

variable {G : Geometry} {A : ThinPartAmbientL2.Cover G.group G.disjoint}

local notation "μ" => BolzaSpectralInput.nativeVolume G
local notation "V" => Reference.H1 G A
local notation "val" => Reference.value G A
local notation "d" => BoundCertificate.NativeVariation.coefficient (G := G) (A := A)
local notation "field" => SignedAlphaCyclic.rawDirection G
local notation "ν" => GeneratorTransport.sourceSelected MeasurableFrame.canonicalCover G.rho
local notation "σR" => GlobalReflection.sign

/-- The reflection acts by the opposite real signs on the unnormalized
imaginary fields. The common WP factor and the third-axis sign are real. -/
theorem field_reflection (ch : FormPullback.Change μ) (n : ℝ)
    (hImag : ∀ k, ch.beltrami (Complex.I • ν k) = ((-σR k : ℝ) : ℂ) • (Complex.I • ν k))
    (k : Fin 3) : ch.beltrami (field n k) = (-σR k) • field n k := by
  let r := HarmonicBasis.scale G * T3Corrector.dt k
  have hScale : field n k = ((n * r : ℝ) : ℂ) • (Complex.I • ν k) := by
    rw [SignedAlphaCyclic.rawDirection, IntegralMixedTransport.axis_scaled]
    change n • (Complex.I • (r • ν k)) = _
    rw [smul_comm Complex.I r, smul_smul, CharacterPremiseLaws.smul_ofReal]
  rw [hScale, ChangeComp.beltrami_smul, hImag k]
  funext p
  simp only [Pi.smul_apply, smul_eq_mul, Complex.real_smul]
  ring

private theorem reflection_sign_cancel (k : Fin 3) :
    (-σR k) * σR (k + 1) * σR (k + 2) = 1 := by
  fin_cases k <;> norm_num [GlobalReflection.sign]

/-- The actual antiholomorphic reflection preserves the signed density of
any weak trial triple carrying the stated ordered reflection law. -/
theorem density_reflection (n : ℝ) (f : Fin 3 → V)
    (hTrial : ∀ i, (fun p => val (f i) (GlobalReflection.homeomorph p)) =ᵐ[μ]
      fun p => σR i * val (f i) p) :
    (fun p => SignedAlphaCyclic.density n f (GlobalReflection.homeomorph p)) =ᵐ[μ]
      SignedAlphaCyclic.density n f := by
  obtain ⟨R, ch, hVal, _, _, _, hMap, _, hGrad, _, hImag⟩ :=
    ReflectionBeltramiAction.reflection_beltrami_change G A
  let hC : FormPullback.Change μ := ch
  have hCov : ∀ i, hC.covector (d (f i)) =ᵐ[μ] σR i • d (f i) :=
    SignedAlphaDensityTransport.covectors hC GlobalReflection.homeomorph R hVal hGrad
      f (Equiv.refl _) σR hTrial
  have hBel (k : Fin 3) : hC.beltrami (field n k) =ᵐ[μ] (-σR k) • field n k :=
    Filter.EventuallyEq.of_eq (field_reflection hC n hImag k)
  have h := SignedAlphaDensityTransport.density_invariant hC n f (Equiv.refl _) σR
    (fun k => -σR k) reflection_sign_cancel hBel hCov
  filter_upwards [h] with p hp
  change SignedAlphaCyclic.density n f (ch.map p) = _ at hp
  rwa [hMap p] at hp

/-- The established Temple trial is stored as `(Z,X,Y)`. Shift its index
to read the actual reflection law in `(X,Y,Z)` order. -/
theorem raw5_value_reflection (i : Fin 3) :
    (fun p => val (HLineTrial.trial G A (i + 1)) (GlobalReflection.homeomorph p)) =ᵐ[μ]
      fun p => σR i * val (HLineTrial.trial G A (i + 1)) p := by
  letI := LocalMaximalityModelMetric.bundle (gC := G.metric)
  let rawVal := LocalMaximalitySourceRayleigh.valueLinear G.group G.disjoint G.projection G.quotient
    G.projection_eq G.localDiffeo (LocalMaximalityCurveDensityRegularity.cover_isometry
      G.metric G.projection G.localDiffeo G.pullback) A (NativeMemberUnionTemple.raw5 G A (i + 1))
  have hValue := NativeMemberUnionTemple.raw5_value G A (i + 1)
  have hMeasure : MeasurePreserving (GlobalReflection.homeomorph : Space → Space) μ μ :=
    T3NativeReflectionAction.reflection_measurePreserving G
  have hSign : NativeConeReflectionEntries.trialSign (i + 1) = σR i := by
    fin_cases i <;> norm_num [NativeConeReflectionEntries.trialSign, GlobalReflection.sign]
  filter_upwards [hMeasure.quasiMeasurePreserving.ae_eq_comp hValue, hValue] with p hp hq
  simp only [Function.comp_apply] at hp
  change rawVal (GlobalReflection.homeomorph p) = σR i * rawVal p
  calc
    rawVal (GlobalReflection.homeomorph p) = _ := hp
    _ = σR i * rawVal p := by
      rw [NativeConeReflectionEntries.component_reflection, hSign]
      exact congrArg (fun u : ℝ => σR i * u) hq.symm

/-- The reflection step has an instance on the native Raw5 trial. -/
theorem raw5_density_reflection (n : ℝ) :
    (fun p => SignedAlphaCyclic.density n (fun i => HLineTrial.trial G A (i + 1))
      (GlobalReflection.homeomorph p)) =ᵐ[μ]
      SignedAlphaCyclic.density n (fun i => HLineTrial.trial G A (i + 1)) :=
  density_reflection n _ raw5_value_reflection

end Bolza.KYBall.SignedAlphaReflection
