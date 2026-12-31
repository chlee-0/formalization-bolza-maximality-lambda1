/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.SignedAlphaDensityTransport
import Bolza.NativeRotationCoordinates

/-! The four holomorphic generators in the KY signed density reduction.
The supplied trial laws concern the weak H1 values in `(X,Y,Z)` order. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Bolza.KYBall.SignedAlphaHolomorphic

open GluedCurve MeasureTheory WPNativeBolzaEvaluation
open GeneratorTransport (Generator)
open NativeTraceCovariance (axes axes_index)
open IntegralMixedTransport (Rotation)

attribute [local instance] T3AxialBaseline.sourcePseudoMetric
  T3AxialBaseline.sourceCharts T3AxialBaseline.sourceManifold

variable {G : Geometry} {A : ThinPartAmbientL2.Cover G.group G.disjoint}

local notation "μ" => BolzaSpectralInput.nativeVolume G
local notation "V" => Reference.H1 G A
local notation "val" => Reference.value G A
local notation "field" => SignedAlphaCyclic.rawDirection G
local notation "ν" => GeneratorTransport.sourceSelected MeasurableFrame.canonicalCover G.rho

/-- Convert from native generator names to the KY frame convention. -/
def rotation : Generator → Rotation
  | .reciprocal => .halfX
  | .negation => .halfZ
  | .cycle => .cycle

private theorem generator_field (g : Generator) (ch : FormPullback.Change μ) (n : ℝ)
    (hAnti : ch.anti = false)
    (hB : ∀ k, ch.beltrami (ν k) = (g.sign k : ℂ) • ν (g.index k)) (k : Fin 3) :
    ch.beltrami (field n k) = (rotation g).sign k • field n (axes g k) := by
  funext p
  simp only [SignedAlphaCyclic.rawDirection, IntegralMixedTransport.axis_scaled,
    ← CharacterPremiseLaws.smul_ofReal, GeneratorBeltramiImag.beltrami_smul, hAnti,
    FormPullback.twist, Bool.false_eq_true, if_false, hB, Pi.smul_apply, smul_eq_mul, axes_index]
  cases g <;> fin_cases k <;>
    norm_num [rotation, Rotation.sign, Generator.index, Generator.sign,
      Octahedral.charX, Octahedral.charZ, T3Corrector.dt, Complex.ofReal_mul, Complex.ofReal_neg] <;> ring

private theorem generator_sign_cancel (g : Generator) (k : Fin 3) :
    (rotation g).sign k * (rotation g).sign (k + 1) * (rotation g).sign (k + 2) = 1 := by
  cases g <;> fin_cases k <;> norm_num [rotation, Rotation.sign]

/-- The actual reciprocal, negation and cycle preserve the signed density
for weak trial columns with the corresponding signed pullback law. -/
theorem density_generator (g : Generator) (n : ℝ) (f : Fin 3 → V)
    (hTrial : ∀ i, (fun p => val (f i) (g.homeomorph p)) =ᵐ[μ]
      fun p => (rotation g).sign i * val (f (axes g i)) p) :
    (fun p => SignedAlphaCyclic.density n f (g.homeomorph p)) =ᵐ[μ] SignedAlphaCyclic.density n f := by
  obtain ⟨R, ch, hVal, _, _, hMap, hAnti, hGrad, hB⟩ :=
    GeneratorBeltramiAction.generator_beltrami_change G A g
  let changeNative : FormPullback.Change μ := ch
  have h := SignedAlphaDensityTransport.density_invariant changeNative n f (axes g)
    (rotation g).sign (rotation g).sign (generator_sign_cancel g)
    (fun k => Filter.EventuallyEq.of_eq (generator_field g changeNative n hAnti hB k))
    (SignedAlphaDensityTransport.covectors changeNative g.homeomorph R hVal hGrad
      f (axes g) (rotation g).sign hTrial)
  filter_upwards [h] with p hp
  change SignedAlphaCyclic.density n f (ch.map p) = _ at hp
  rwa [hMap p] at hp

private theorem quarter_field (ch : FormPullback.Change μ) (n : ℝ) (hAnti : ch.anti = false)
    (hB : ∀ k, ch.beltrami (ν k) = (NativeQuarterSource.sourceSign k : ℂ) •
      ν (NativeQuarterSource.sourceIndex k)) (k : Fin 3) :
    ch.beltrami (field n k) = NativeQuarterSource.sourceSign k •
      field n (Equiv.swap (0 : Fin 3) 1 k) := by
  funext p
  simp only [SignedAlphaCyclic.rawDirection, IntegralMixedTransport.axis_scaled,
    ← CharacterPremiseLaws.smul_ofReal, GeneratorBeltramiImag.beltrami_smul, hAnti,
    FormPullback.twist, Bool.false_eq_true, if_false, hB, Pi.smul_apply, smul_eq_mul]
  fin_cases k <;>
    norm_num [NativeQuarterSource.sourceSign, NativeQuarterSource.sourceIndex, T3Corrector.dt,
      Equiv.swap_apply_def, Complex.ofReal_mul, Complex.ofReal_neg] <;> ring

private theorem quarter_sign_cancel (k : Fin 3) :
    NativeQuarterSource.sourceSign k * Rotation.quarter.sign (k + 1) *
      Rotation.quarter.sign (k + 2) = 1 := by
  fin_cases k <;> norm_num [NativeQuarterSource.sourceSign, Rotation.sign]

/-- The quarter turn reverses the order of the complementary pair when
required. The real part of the gradient product is symmetric in that pair. -/
theorem density_quarter (n : ℝ) (f : Fin 3 → V)
    (hTrial : ∀ i, (fun p => val (f i) (GlobalQuarter.homeomorph p)) =ᵐ[μ]
      fun p => Rotation.quarter.sign i * val (f (Equiv.swap (0 : Fin 3) 1 i)) p) :
    (fun p => SignedAlphaCyclic.density n f (GlobalQuarter.homeomorph p)) =ᵐ[μ]
      SignedAlphaCyclic.density n f := by
  obtain ⟨R, ch, hMap, hAnti, hVal, hB, hGrad⟩ := NativeQuarterH1Change.quarter_h1_change G A
  let changeNative : FormPullback.Change μ := ch
  have h := SignedAlphaDensityTransport.density_invariant changeNative n f (Equiv.swap 0 1)
    Rotation.quarter.sign NativeQuarterSource.sourceSign quarter_sign_cancel
    (fun k => Filter.EventuallyEq.of_eq (quarter_field changeNative n hAnti hB k))
    (SignedAlphaDensityTransport.covectors changeNative GlobalQuarter.homeomorph R hVal hGrad
      f (Equiv.swap 0 1) Rotation.quarter.sign hTrial)
  filter_upwards [h] with p hp
  change SignedAlphaCyclic.density n f (ch.map p) = _ at hp
  rwa [hMap p] at hp

end Bolza.KYBall.SignedAlphaHolomorphic
