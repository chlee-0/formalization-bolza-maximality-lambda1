/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.MassFields
import Bolza.KYBall.AreaResponseMemberData
import Bolza.T3NativeTrialLaws

noncomputable section

namespace Bolza.KYBall.JoinMassSigns

open GluedCurve MeasureTheory WPNativeBolzaEvaluation GeneratorTransport
open scoped Manifold ContDiff BigOperators

attribute [local instance] T3AxialBaseline.sourcePseudoMetric
  T3AxialBaseline.sourceCharts T3AxialBaseline.sourceManifold

variable {G : Geometry} {A : ThinPartAmbientL2.Cover G.group G.disjoint}

local notation "μ" => BolzaSpectralInput.nativeVolume G

private def signX : Fin 3 → ℝ := ![1, -1, -1]
private def signZ : Fin 3 → ℝ := ![-1, -1, 1]

private theorem phi_x (P : Inputs.Frame G A) (p : Space) (i : Fin 3) :
    P.phi i (Generator.reciprocal.homeomorph p) = signX i * P.phi i p := by
  rw [P.rotation]
  fin_cases i <;> norm_num [SphereGeneratorAction.matrix, Octahedral.turnX,
    Fin.sum_univ_three, signX]

private theorem phi_z (P : Inputs.Frame G A) (p : Space) (i : Fin 3) :
    P.phi i (Generator.negation.homeomorph p) = signZ i * P.phi i p := by
  rw [P.rotation]
  fin_cases i <;> norm_num [SphereGeneratorAction.matrix, Octahedral.turnZ,
    Fin.sum_univ_three, signZ]

private theorem entry_zero (P : Inputs.Frame G A) (g : Generator) (s : Fin 3 → ℝ)
    (hs : ∀ i, s i ^ 2 = 1)
    (hPhi : ∀ p i, P.phi i (g.homeomorph p) = s i * P.phi i p)
    (i j : Fin 3) (hij : s i * s j = -1) :
    (∫ p, MassFields.F0 P p * (P.phi i p * P.phi j p) ∂μ) = 0 := by
  let f (p : Space) := MassFields.F0 P p * (P.phi i p * P.phi j p)
  have hF (p : Space) : MassFields.F0 P (g.homeomorph p) = MassFields.F0 P p := by
    simp only [MassFields.F0, Inputs.F, hPhi, mul_pow, hs, one_mul]
  have hOdd (p : Space) : f (g.homeomorph p) = -f p := by
    dsimp only [f]
    rw [hF, hPhi p i, hPhi p j]
    linear_combination (MassFields.F0 P p * P.phi i p * P.phi j p) * hij
  have hvol : MeasurePreserving g.homeomorph μ μ := by
    rw [AreaResponseMemberData.volume_eq_atlas]
    exact T3NativeWPGenerators.native_measurePreserving G g
  have h := hvol.integral_comp g.homeomorph.measurableEmbedding f
  simp only [hOdd, integral_neg] at h
  change (∫ p, f p ∂μ) = 0
  linarith only [h]

private theorem off_entry (P : Inputs.Frame G A) (i j : Fin 3) (hij : i ≠ j) :
    (∫ p, MassFields.F0 P p * (P.phi i p * P.phi j p) ∂μ) = 0 := by
  by_cases h : i = 0 ∨ j = 0
  · apply entry_zero P .reciprocal signX (fun k => by fin_cases k <;> norm_num [signX]) (phi_x P)
    fin_cases i <;> fin_cases j <;> norm_num [Fin.ext_iff] at h <;>
      norm_num [Fin.ext_iff] at hij <;> norm_num [signX]
  · apply entry_zero P .negation signZ (fun k => by fin_cases k <;> norm_num [signZ]) (phi_z P)
    fin_cases i <;> fin_cases j <;> norm_num [Fin.ext_iff] at h <;>
      norm_num [Fin.ext_iff] at hij <;> norm_num [signZ]

/-- The even sign changes make each off-diagonal entry vanish. -/
theorem even_sign_orthogonality (P : Inputs.Frame G A) : MassFields.EvenSignOrthogonality P := by
  intro e
  unfold MassFields.phiU MassFields.phi
  rw [MassIdentity.integral_quad_mul G _ P.phi (MassFields.F0 P)
    (fun i => (P.smooth i).continuous) ((MassFields.continuous_F P).sub continuous_const)]
  apply Finset.sum_eq_zero
  intro i _
  apply Finset.sum_eq_zero
  intro j _
  by_cases hij : i = j
  · subst j
    have h : Budgets.U e i i = 0 := by
      fin_cases i <;> simp [Budgets.U, Budgets.O, Matrix.smul_apply]
    rw [h, zero_mul]
  · rw [off_entry P i j hij, mul_zero]

end Bolza.KYBall.JoinMassSigns
