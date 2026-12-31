/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.SpectralTrace.SigmaCapFormulaKernel
import Bolza.SpectralTrace.RhoCapKernel
import Bolza.SpectralTrace.RhoCapCoefficients
import Bolza.SpectralTrace.RhoCapOrbital
import Bolza.SpectralTrace.SigmaCapFormulaIdentity
import Bolza.SpectralTrace.SigmaCapFormulaOrbital

/-! The Fourier-side cap for the geometric rotation representation.
-/

noncomputable section
set_option autoImplicit false

namespace Bolza.SpectralTrace.RhoCapFormula

open MeasureTheory Set
open scoped UpperHalfPlane BigOperators Matrix
open BolzaTriangleGeometry (orientedFundamentalPolygon)
open BolzaTriangleGeometryNormalizer (orientedGroup)
open ConvolutionLineTest (lineTest)
open SigmaCapClassesElliptic (coneOrder coneRotation)
open SigmaCapClassesProfile (halfProfile k₂)
open RhoCharacter (rhoChar)
open RhoCapKernel (kα rhoKernel sqrt_two_half_lt_one)
open ThinPartAmbientCharts (action)
open TwistedKernel (kernel)

local notation "F" => orientedFundamentalPolygon

private theorem integrableOn_lineTest_mul_kα {α : ℝ} (hα : α < 1) :
    IntegrableOn (fun x => lineTest x * kα α x) (Ioi 0) :=
  SigmaCapFormulaKernel.integrableOn_lineTest_mul_cosh_div hα

private theorem integral_rhoKernel :
    (∫ x in Ioi (0 : ℝ), lineTest x * rhoKernel x) =
      (1 / 4) *
        ((∫ x in Ioi (0 : ℝ), lineTest x * kα (Real.sqrt 2 / 2) x) +
          (∫ x in Ioi (0 : ℝ), lineTest x * kα (-(Real.sqrt 2 / 2)) x) -
          (∫ x in Ioi (0 : ℝ), lineTest x * kα 0 x)) -
        (1 / 8) * (∫ x in Ioi (0 : ℝ), lineTest x * kα (-1) x) := by
  let p : ℝ → ℝ := fun x => lineTest x * kα (Real.sqrt 2 / 2) x
  let n : ℝ → ℝ := fun x => lineTest x * kα (-(Real.sqrt 2 / 2)) x
  let z : ℝ → ℝ := fun x => lineTest x * kα 0 x
  let m : ℝ → ℝ := fun x => lineTest x * kα (-1) x
  have hp : IntegrableOn p (Ioi 0) := integrableOn_lineTest_mul_kα sqrt_two_half_lt_one
  have hn : IntegrableOn n (Ioi 0) := integrableOn_lineTest_mul_kα (α := -(Real.sqrt 2 / 2)) (by
    linarith [Real.sqrt_nonneg 2])
  have hz : IntegrableOn z (Ioi 0) := integrableOn_lineTest_mul_kα (α := 0) (by norm_num)
  have hm : IntegrableOn m (Ioi 0) := integrableOn_lineTest_mul_kα (α := -1) (by norm_num)
  calc
    _ = ∫ x in Ioi (0 : ℝ), (1 / 4) * (p x + n x - z x) - (1 / 8) * m x := by
      refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
      dsimp only [rhoKernel, p, n, z, m]
      ring
    _ = _ := by
      have hpn : IntegrableOn (fun x => p x + n x) (Ioi 0) := hp.add hn
      have hpnz : IntegrableOn (fun x => p x + n x - z x) (Ioi 0) := hpn.sub hz
      have hfirst : IntegrableOn (fun x => (1 / 4) * (p x + n x - z x)) (Ioi 0) :=
        hpnz.const_mul (1 / 4)
      have hlast : IntegrableOn (fun x => (1 / 8) * m x) (Ioi 0) := hm.const_mul (1 / 8)
      rw [integral_sub hfirst hlast, integral_const_mul, integral_const_mul,
        integral_sub hpn hz, integral_add hp hn]

private theorem elliptic_sum :
    letI := action orientedGroup
    (∑ i : Fin 3, ∑ n ∈ Finset.Ico 1 (coneOrder i),
      Matrix.trace (rhoChar (coneRotation i ^ n)).val / (coneOrder i : ℂ) *
        ∫ z : ℍ, k₂ (dist z ((coneRotation i ^ n) • z))) =
      ((∫ x in Ioi (0 : ℝ), lineTest x * rhoKernel x : ℝ) : ℂ) := by
  letI := action orientedGroup
  let J : ℝ → ℂ := fun α => ((∫ x in Ioi (0 : ℝ), lineTest x * kα α x : ℝ) : ℂ)
  calc
    _ = ∑ i : Fin 3, ∑ n ∈ Finset.Ico 1 (coneOrder i),
      Matrix.trace (rhoChar (coneRotation i ^ n)).val / (coneOrder i : ℂ) *
        J (Real.cos (2 * Real.pi * (n : ℝ) / (coneOrder i : ℝ))) := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun n hn => ?_
      obtain ⟨hn, hlt⟩ := Finset.mem_Ico.mp hn
      exact congrArg (fun a : ℂ => Matrix.trace (rhoChar (coneRotation i ^ n)).val /
        (coneOrder i : ℂ) * a) (SigmaCapFormulaOrbital.cone_integral i n hn hlt)
    _ = _ := by
      rw [RhoCapCoefficients.sum_character J, integral_rhoKernel]
      dsimp only [J]
      push_cast <;> ring

theorem cap_formula :
    letI := action orientedGroup
    (hshort : ∀ γ : orientedGroup, ∀ z : ℍ, dist z (γ • z) ≤ 6 / 5 → ∃ w : ℍ, γ • w = w) →
    (((∫ z in F, ∫ w in F, ∑ i, ∑ j, ‖kernel rhoChar halfProfile z w i j‖ ^ 2) : ℝ) : ℂ) =
      ((-(1 / 8) * (∫ x in Ioi (0 : ℝ), deriv lineTest x / Real.sinh (x / 2)) +
        (∫ x in Ioi (0 : ℝ), lineTest x * rhoKernel x) : ℝ) : ℂ) := by
  letI := action orientedGroup
  intro hshort
  rw [RhoCapOrbital.cap_orbital rhoChar hshort, SigmaCapFormulaIdentity.identity_term, elliptic_sum,
    ← Complex.ofReal_add]

theorem cap_formula_real :
    letI := action orientedGroup
    (hshort : ∀ γ : orientedGroup, ∀ z : ℍ, dist z (γ • z) ≤ 6 / 5 → ∃ w : ℍ, γ • w = w) →
    (∫ z in F, ∫ w in F, ∑ i, ∑ j, ‖kernel rhoChar halfProfile z w i j‖ ^ 2) =
      -(1 / 8) * (∫ x in Ioi (0 : ℝ), deriv lineTest x / Real.sinh (x / 2)) +
        (∫ x in Ioi (0 : ℝ), lineTest x * rhoKernel x) := by
  letI := action orientedGroup
  intro hshort
  exact Complex.ofReal_injective (cap_formula hshort)

end Bolza.SpectralTrace.RhoCapFormula
