/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.JoinBeta
import Bolza.T3NativeQuarter
import Bolza.T3NativeTrialLaws

noncomputable section

namespace Bolza.KYBall.JoinBetaMoments

open GluedCurve MeasureTheory WPNativeBolzaEvaluation
open JoinBeta
open scoped BigOperators InnerProductSpace

variable {G : Geometry} {A : ThinPartAmbientL2.Cover G.group G.disjoint}

local notation "μ" => BolzaSpectralInput.nativeVolume G

private theorem paired_cycle_diagonal (I : Fin 3 → Fin 3 → ℝ)
    (hC : ∀ i j, I i j = I (i + 2) (j + 2)) (i : Fin 3) :
    I i i = I 0 0 := by
  fin_cases i
  · rfl
  · exact hC 1 1
  · exact (hC 2 2).trans (hC 1 1)

private theorem paired_cycle_off (I : Fin 3 → Fin 3 → ℝ)
    (hC : ∀ i j, I i j = I (i + 2) (j + 2)) (hQ : I 1 0 = I 0 1)
    (i j : Fin 3) (hij : i ≠ j) : I i j = I 0 1 := by
  fin_cases i <;> fin_cases j
  · exact (hij rfl).elim
  · rfl
  · exact (hC 0 2).trans ((hC 2 1).trans hQ)
  · exact hQ
  · exact (hij rfl).elim
  · exact hC 1 2
  · exact (hC 2 0).trans (hC 1 2)
  · exact (hC 2 1).trans hQ
  · exact (hij rfl).elim

private theorem cycle_round (p : Space) (i : Fin 3) :
    Budgets.round (GeneratorTransport.Generator.cycle.homeomorph p) i = Budgets.round p (i + 2) := by
  have h := congrArg Subtype.val
    (SphereGeneratorAction.actual_action .cycle p)
  change (SphereMarking.surface (GeneratorTransport.Generator.cycle.homeomorph p)).val =
    SphereGeneratorAction.ambient .cycle (SphereMarking.surface p).val at h
  unfold Budgets.round
  rw [h]
  fin_cases i <;> rfl

private theorem quarter_round (p : Space) :
    Budgets.round (GlobalQuarter.homeomorph p) 1 = Budgets.round p 0 := by
  exact NativeQuarterCovariance.coordinates_quarter_two p

private theorem cycle_phi (P : Inputs.Frame G A) (p : Space) (i : Fin 3) :
    P.phi i (GeneratorTransport.Generator.cycle.homeomorph p) = P.phi (i + 2) p := by
  rw [P.rotation]
  fin_cases i <;> norm_num [SphereGeneratorAction.matrix, Octahedral.cycle, Fin.sum_univ_three]

private theorem quarter_phi (P : Inputs.Frame G A) (p : Space) :
    P.phi 0 (GlobalQuarter.homeomorph p) = -P.phi 1 p := by
  simpa [NativeQuarterCovariance.frameSign, NativeQuarterCovariance.framePerm] using P.quarter p 0

/-- Permutation moments on the native area from the scalar Beltrami trace
and polarized gradient covariance at the actual cycle and quarter turn. -/
theorem permutation_moments_of_upstream (P : Inputs.Frame G A)
    (hSC : ∀ᵐ p ∂μ, Inputs.S G (GeneratorTransport.Generator.cycle.homeomorph p) = Inputs.S G p)
    (hSQ : ∀ᵐ p ∂μ, Inputs.S G (GlobalQuarter.homeomorph p) = Inputs.S G p)
    (hGC : ∀ i j, ∀ᵐ p ∂μ,
      Inputs.gradPair G (P.phi i) (P.phi j) (GeneratorTransport.Generator.cycle.homeomorph p) =
        Inputs.gradPair G (P.phi (i + 2)) (P.phi (j + 2)) p)
    (hGQ : ∀ᵐ p ∂μ, Inputs.gradPair G (P.phi 0) (P.phi 0) (GlobalQuarter.homeomorph p) =
        Inputs.gradPair G (P.phi 1) (P.phi 1) p) :
    BetaIntegral.PermutationMoments μ (Inputs.S G) Budgets.round (column P) := by
  let F := GeneratorTransport.Generator.cycle.homeomorph
  let a := BetaIntegral.weightedSquare (Inputs.S G) Budgets.round (column P)
  let b := BetaIntegral.weightedCross (Inputs.S G) Budgets.round (column P)
  let I (i j : Fin 3) := ∫ p, a i j p ∂μ
  let J (i j : Fin 3) := ∫ p, b i j p ∂μ
  have hA (i j : Fin 3) : I i j = I (i + 2) (j + 2) := by
    calc
      I i j = ∫ p, a i j (F p) ∂μ :=
        ((T3NativeTrialLaws.generator_measurePreserving G .cycle).integral_comp
          F.measurableEmbedding (a i j)).symm
      _ = I (i + 2) (j + 2) := by
        apply integral_congr_ae
        filter_upwards [hSC, hGC j j] with p hS hgrad
        simp only [F, a, BetaIntegral.weightedSquare, BetaPointwise.squareTerm, hS,
          ← real_inner_self_eq_norm_sq, column_inner, cycle_round, cycle_phi, hgrad]
  have hB (i j : Fin 3) : J i j = J (i + 2) (j + 2) := by
    calc
      J i j = ∫ p, b i j (F p) ∂μ :=
        ((T3NativeTrialLaws.generator_measurePreserving G .cycle).integral_comp
          F.measurableEmbedding (b i j)).symm
      _ = J (i + 2) (j + 2) := by
        apply integral_congr_ae
        filter_upwards [hSC, hGC i j] with p hS hgrad
        simp only [F, b, BetaIntegral.weightedCross, BetaPointwise.crossTerm, hS,
          column_inner, cycle_round, cycle_phi, hgrad]
  have hQ : I 1 0 = I 0 1 := by
    calc
      I 1 0 = ∫ p, a 1 0 (GlobalQuarter.homeomorph p) ∂μ :=
        ((T3NativeQuarter.quarter_measurePreserving G).integral_comp
          GlobalQuarter.homeomorph.measurableEmbedding (a 1 0)).symm
      _ = I 0 1 := by
        apply integral_congr_ae
        filter_upwards [hSQ, hGQ] with p hS hgrad
        simp only [a, BetaIntegral.weightedSquare, BetaPointwise.squareTerm, hS,
          ← real_inner_self_eq_norm_sq, column_inner, quarter_round, quarter_phi, hgrad]
        ring
  have hSymm : J 1 0 = J 0 1 := by
    apply integral_congr_ae
    exact ae_of_all _ fun p => by
      simp only [b, BetaIntegral.weightedCross, BetaPointwise.crossTerm,
        real_inner_comm (column P p 1) (column P p 0)]
      ring
  exact ⟨paired_cycle_diagonal I hA, paired_cycle_off I hA hQ, paired_cycle_off J hB hSymm⟩

end Bolza.KYBall.JoinBetaMoments
