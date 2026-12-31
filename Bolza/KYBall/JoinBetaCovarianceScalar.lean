/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.Inputs
import Bolza.KYBall.HarmonicBasis
import Bolza.GeneratorBeltramiAction
import Bolza.KYBall.JoinCoefficientTrace
import Bolza.NativeQuarterChange

noncomputable section

namespace Bolza.KYBall.JoinBetaCovarianceScalar

open GluedCurve MeasureTheory WPNativeBolzaEvaluation
open scoped BigOperators InnerProductSpace

variable {G : Geometry}

local notation "μ" => BolzaSpectralInput.nativeVolume G
local notation "NU" => GeneratorTransport.sourceSelected MeasurableFrame.canonicalCover G.rho

private theorem axis_eq (i : Fin 3) (p : Space) :
    Inputs.mu G i p = (HarmonicBasis.scale G : ℂ) * (T3Corrector.dt i : ℂ) * NU i p := by
  let C := MeasurableFrame.canonicalCover
  obtain ⟨l, hl⟩ := C.mem_cell p
  rw [Inputs.mu_eq_nativeMu, T3NativeFullEnergy.nativeMu_field,
    T3QuadraticDictionary.field_coefficients]
  change HarmonicBasis.selected G i p = _
  rw [HarmonicBasis.selected, GeneratorTransport.sourceSelected,
    BeltramiEnergy.selected_of_mem _ _ hl, BeltramiEnergy.selected_of_mem _ _ hl]
  exact HarmonicBasis.local_axis G i (C.side l) (C.kind l) (C.cellLift l ⟨p, hl⟩)

private theorem S_eq_trace (p : Space) :
    Inputs.S G p = HarmonicBasis.scale G ^ 2 * ∑ i : Fin 3, ‖NU i p‖ ^ 2 := by
  unfold Inputs.S
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi : T3Corrector.dt i ^ 2 = 1 := by
    fin_cases i <;> norm_num [T3Corrector.dt]
  rw [axis_eq, norm_mul, norm_mul, mul_pow, mul_pow, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, hi, mul_one]

private theorem trace_transport (ch : FormPullback.Change μ) (π : Fin 3 → Fin 3)
    (hπ : Function.Bijective π) (sign : Fin 3 → ℝ) (hs : ∀ i, sign i ^ 2 = 1)
    (hCoeff : ∀ i, ch.beltrami (NU i) = (sign i : ℂ) • NU (π i)) :
    ∀ᵐ p ∂μ, Inputs.S G (ch.map p) = Inputs.S G p := by
  have htrace := JoinCoefficientTrace.sum_norm_sq_transport ch NU π hπ sign hs hCoeff
  filter_upwards [htrace] with p hp
  calc
    Inputs.S G (ch.map p) = HarmonicBasis.scale G ^ 2 * ∑ i : Fin 3, ‖NU i (ch.map p)‖ ^ 2 :=
      S_eq_trace (G := G) (ch.map p)
    _ = HarmonicBasis.scale G ^ 2 * ∑ i : Fin 3, ‖NU i p‖ ^ 2 :=
      congrArg (fun r : ℝ => HarmonicBasis.scale G ^ 2 * r) hp
    _ = Inputs.S G p := (S_eq_trace (G := G) p).symm

theorem S_generator (A : ThinPartAmbientL2.Cover G.group G.disjoint)
    (g : GeneratorTransport.Generator) :
    ∀ᵐ p ∂μ, Inputs.S G (g.homeomorph p) = Inputs.S G p := by
  obtain ⟨_, ch, _, _, _, hMap, _, _, hCoeff⟩ :=
    GeneratorBeltramiAction.generator_beltrami_change G A g
  have hIndex : Function.Bijective g.index := by
    cases g <;> decide +kernel
  have hSign (i : Fin 3) : g.sign i ^ 2 = 1 := by
    cases g <;> fin_cases i <;>
      norm_num [GeneratorTransport.Generator.sign, Octahedral.charX, Octahedral.charZ]
  filter_upwards [trace_transport ch g.index hIndex g.sign hSign hCoeff] with p hp
  simpa only [hMap p] using hp

theorem S_quarter :
    ∀ᵐ p ∂μ, Inputs.S G (GlobalQuarter.homeomorph p) = Inputs.S G p := by
  obtain ⟨ch, hMap, _, _, hCoeff⟩ := NativeQuarterChange.quarter_change G
  have hIndex : Function.Bijective NativeQuarterSource.sourceIndex := by decide +kernel
  have hSign (i : Fin 3) : NativeQuarterSource.sourceSign i ^ 2 = 1 := by
    fin_cases i <;> norm_num [NativeQuarterSource.sourceSign]
  filter_upwards [trace_transport ch _ hIndex _ hSign hCoeff] with p hp
  simpa only [hMap p] using hp

end Bolza.KYBall.JoinBetaCovarianceScalar
