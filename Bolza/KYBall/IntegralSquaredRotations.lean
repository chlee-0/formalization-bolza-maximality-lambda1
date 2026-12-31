/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.JoinBetaCovarianceGradient
import Bolza.KYBall.JoinBetaCovarianceScalar
import Bolza.KYBall.JoinBeta
import Bolza.T3NativeTrialLaws

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Bolza.KYBall.IntegralSquaredRotations

open GluedCurve MeasureTheory WPNativeBolzaEvaluation GeneratorTransport
open scoped BigOperators

variable {G : Geometry} {A : ThinPartAmbientL2.Cover G.group G.disjoint}

local notation "μ" => BolzaSpectralInput.nativeVolume G

private def index (g : Generator) (i : Fin 3) : Fin 3 :=
  match g with
  | .cycle => i + 2
  | _ => i

private def sign (g : Generator) : Fin 3 → ℝ :=
  match g with
  | .reciprocal => ![1, -1, -1]
  | .negation => ![-1, -1, 1]
  | .cycle => fun _ => 1

private theorem frame_rotate (P : Inputs.Frame G A) (g : Generator) (i : Fin 3)
    (p : Space) :
    P.phi i (g.homeomorph p) = sign g i * P.phi (index g i) p := by
  rw [P.rotation]
  cases g <;> fin_cases i <;>
    norm_num [SphereGeneratorAction.matrix, Octahedral.turnX, Octahedral.turnZ,
      Octahedral.cycle, Fin.sum_univ_three, sign, index]

private theorem diagonal_rotate (P : Inputs.Frame G A) (g : Generator) (i : Fin 3) :
    ∀ᵐ p ∂μ, Inputs.gradPair G (P.phi i) (P.phi i) (g.homeomorph p) =
      Inputs.gradPair G (P.phi (index g i)) (P.phi (index g i)) p := by
  obtain ⟨R, ch, hVal, _, _, hMap, _, hCov, _⟩ :=
    GeneratorBeltramiAction.generator_beltrami_change G A g
  obtain ⟨_, _, _, D, _, hD⟩ := T3NativeH1Coefficient.quotient_admission G A
  have hVal' (u : Reference.H1 G A) :
      (Reference.value G A (R u) : Space → ℝ) =ᵐ[μ]
        fun p => Reference.value G A u (ch.map p) := by
    filter_upwards [hVal u] with p hp
    simpa only [hMap p] using hp
  have hPhi (p : Space) : P.phi i (ch.map p) = sign g i * P.phi (index g i) p := by
    rw [hMap, frame_rotate]
  have hs : sign g i * sign g i = 1 := by
    cases g <;> fin_cases i <;> norm_num [sign]
  filter_upwards [JoinBetaCovarianceGradient.frame_pair_transport P ch R D hD (hCov D hD)
    hVal' i i (index g i) (index g i) (sign g i) (sign g i) hPhi hPhi] with p hp
  simpa only [hMap p, hs, one_mul] using hp

/-- The summed gradient density is scalar under the actual native rotations. -/
theorem gradSquare_rotate (P : Inputs.Frame G A) (g : Generator) :
    ∀ᵐ p ∂μ, Inputs.gradSquare P (g.homeomorph p) = Inputs.gradSquare P p := by
  filter_upwards [diagonal_rotate P g 0, diagonal_rotate P g 1, diagonal_rotate P g 2]
    with p h0 h1 h2
  simp only [Inputs.gradSquare, Fin.sum_univ_three, h0, h1, h2]
  cases g
  · rfl
  · rfl
  · let d (i : Fin 3) := Inputs.gradPair G (P.phi i) (P.phi i) p
    change d 2 + d 0 + d 1 = d 0 + d 1 + d 2
    ring

private theorem round_rotate (g : Generator) (p : Space) (i : Fin 3) :
    Budgets.round (g.homeomorph p) i = sign g i * Budgets.round p (index g i) := by
  have h := congrArg (fun q : SphereMarking.Sphere => q.val i)
    (SphereGeneratorAction.actual_action g p)
  change Budgets.round (g.homeomorph p) i =
    SphereGeneratorAction.ambient g (SphereMarking.surface p).val i at h
  rw [h]
  cases g <;> fin_cases i <;> simp [SphereGeneratorAction.ambient, Budgets.round, sign, index]

def moment (P : Inputs.Frame G A) (i j : Fin 3) (p : Space) : ℝ :=
  (Inputs.S G p * Inputs.gradSquare P p) * (Budgets.round p i * Budgets.round p j)

/-- The two half-turns change the signs of the off-diagonal moments.
The cycle sends each diagonal moment to the next one. -/
private theorem moment_rotate (P : Inputs.Frame G A) (g : Generator) (i j : Fin 3) :
    (∫ p, moment P i j p ∂μ) =
      (sign g i * sign g j) * ∫ p, moment P (index g i) (index g j) p ∂μ := by
  calc
    _ = ∫ p, moment P i j (g.homeomorph p) ∂μ :=
      ((T3NativeTrialLaws.generator_measurePreserving G g).integral_comp
        g.homeomorph.measurableEmbedding (moment P i j)).symm
    _ = ∫ p, (sign g i * sign g j) * moment P (index g i) (index g j) p ∂μ := by
      apply integral_congr_ae
      filter_upwards [gradSquare_rotate P g, JoinBetaCovarianceScalar.S_generator A g]
        with p hg hs
      simp only [moment, hg, hs, round_rotate]
      ring
    _ = _ := integral_const_mul _ _

theorem moment_off (P : Inputs.Frame G A) (i j : Fin 3) (hij : i ≠ j) :
    (∫ p, moment P i j p ∂μ) = 0 := by
  have h : sign .reciprocal i * sign .reciprocal j = -1 ∨
      sign .negation i * sign .negation j = -1 := by
    fin_cases i <;> fin_cases j <;>
      first | exact (hij rfl).elim | norm_num [sign]
  rcases h with h | h
  · have hm := moment_rotate P .reciprocal i j
    simp only [h, index, neg_one_mul] at hm
    linarith only [hm]
  · have hm := moment_rotate P .negation i j
    simp only [h, index, neg_one_mul] at hm
    linarith only [hm]

theorem moment_cycle (P : Inputs.Frame G A) (i : Fin 3) :
    (∫ p, moment P i i p ∂μ) = ∫ p, moment P (i + 2) (i + 2) p ∂μ := by
  simpa only [index, sign, mul_one, one_mul] using moment_rotate P .cycle i i

end Bolza.KYBall.IntegralSquaredRotations
