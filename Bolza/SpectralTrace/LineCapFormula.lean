/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.SpectralTrace.LineExclusion
import Bolza.SpectralTrace.RhoCapBound

noncomputable section
set_option autoImplicit false

namespace Bolza.SpectralTrace.LineCapFormula

open MeasureTheory Set
open scoped UpperHalfPlane BigOperators Matrix
open BolzaTriangleGeometry (orientedFundamentalPolygon)
open BolzaTriangleGeometryNormalizer (orientedGroup)
open ConvolutionLineTest (lineTest)
open SigmaCapClassesElliptic (coneOrder coneRotation)
open SigmaCapClassesProfile (halfProfile k₂)
open ThinPartAmbientCharts (action)
open TwistedKernel (kernel)
open LineExclusion (kα lineKernel)

local notation "F" => orientedFundamentalPolygon
local instance : MulAction orientedGroup ℍ := action orientedGroup

private def angles : Fin 5 → ℝ :=
  ![Real.sqrt 2 / 2, -(Real.sqrt 2 / 2), 0, -1, -(1 / 2)]

private def weights (s : ℝ) : Fin 5 → ℝ :=
  ![3 * s / 4, 3 * s / 4, 3 / 4, 3 * (1 / 8 + s / 2), 2]

private theorem angles_lt_one (i : Fin 5) : angles i < 1 := by
  fin_cases i
  · exact RhoCapKernel.sqrt_two_half_lt_one
  · change -(Real.sqrt 2 / 2) < 1
    linarith [Real.sqrt_nonneg 2]
  all_goals norm_num [angles]

private theorem integral_lineKernel (s : ℝ) :
    (∫ x in Ioi (0 : ℝ), lineTest x * lineKernel s x) =
      ∑ i : Fin 5, weights s i * ∫ x in Ioi (0 : ℝ), lineTest x * kα (angles i) x := by
  have h (i : Fin 5) : IntegrableOn (fun x => lineTest x * kα (angles i) x) (Ioi 0) :=
    SigmaCapFormulaKernel.integrableOn_lineTest_mul_cosh_div (angles_lt_one i)
  calc
    _ = ∫ x in Ioi (0 : ℝ), ∑ i : Fin 5, weights s i * (lineTest x * kα (angles i) x) := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun x => by
        simp [Fin.sum_univ_succ, angles, weights, lineKernel] <;> ring
    _ = _ := by
      rw [integral_finsetSum Finset.univ (fun i _ => (h i).const_mul (weights s i))]
      simp only [integral_const_mul]

/-- The actual triangle cap with the cone traces of the scalar twist.
The trace values are read from the unitary representation in the application. -/
theorem cap_formula (χ : orientedGroup →* Matrix.unitaryGroup (Fin 3) ℂ)
    (s : ℝ) (hs : s ^ 2 = 1)
    (hTrace : ∀ (i : Fin 3) (n : ℕ), n ∈ Finset.Ico 1 (coneOrder i) →
      Matrix.trace (χ (coneRotation i ^ n)).val = 3 * (![↑s, 1, ↑s] i) ^ n) :
    (∫ z in F, ∫ w in F, ∑ i, ∑ j, ‖kernel χ halfProfile z w i j‖ ^ 2) =
      -(1 / 8) * (∫ x in Ioi (0 : ℝ), deriv lineTest x / Real.sinh (x / 2)) +
        (∫ x in Ioi (0 : ℝ), lineTest x * lineKernel s x) := by
  let J (α : ℝ) : ℂ := ((∫ x in Ioi (0 : ℝ), lineTest x * kα α x : ℝ) : ℂ)
  have hcone : (∑ i : Fin 3, ∑ n ∈ Finset.Ico 1 (coneOrder i),
      Matrix.trace (χ (coneRotation i ^ n)).val / (coneOrder i : ℂ) *
        ∫ z : ℍ, k₂ (dist z ((coneRotation i ^ n) • z))) =
      ∑ i : Fin 3, ∑ n ∈ Finset.Ico 1 (LineExclusion.coneOrder i),
        3 * (![↑s, 1, ↑s] i) ^ n / (LineExclusion.coneOrder i : ℂ) *
          J (Real.cos (2 * Real.pi * (n : ℝ) / (LineExclusion.coneOrder i : ℝ))) := by
    change _ = ∑ i : Fin 3, ∑ n ∈ Finset.Ico 1 (coneOrder i), _
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun n hn => ?_
    obtain ⟨hn₁, hn₂⟩ := Finset.mem_Ico.mp hn
    rw [hTrace i n hn, SigmaCapFormulaOrbital.cone_integral i n hn₁ hn₂] <;> rfl
  apply Complex.ofReal_injective
  rw [RhoCapOrbital.cap_orbital χ ShortDisplacement.short_displacement_fixed,
    SigmaCapFormulaIdentity.identity_term, hcone,
    LineExclusion.sum_character _ (by exact_mod_cast hs) J, Complex.ofReal_add, integral_lineKernel]
  congr 1
  simp [Fin.sum_univ_succ, J, weights, angles] <;> push_cast <;> ring

set_option pp.fullNames true in
#print axioms cap_formula

end Bolza.SpectralTrace.LineCapFormula
