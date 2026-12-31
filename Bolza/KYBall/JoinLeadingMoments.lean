/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.JoinLeading
import Bolza.KYBall.JoinBetaCovarianceGradient
import Bolza.KYBall.JoinBetaCovarianceScalar
import Bolza.T3NativeTrialLaws

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Bolza.KYBall.JoinLeadingMoments

open GluedCurve MeasureTheory WPNativeBolzaEvaluation GeneratorTransport JoinLeading
open scoped BigOperators InnerProductSpace ENNReal

variable {G : Geometry} {A : ThinPartAmbientL2.Cover G.group G.disjoint}

local notation "μ" => BolzaSpectralInput.nativeVolume G
local notation "H" => Reference.H1 G A
local notation "val" => Reference.value G A
local notation "dϕ" => fun (P : Inputs.Frame G A) i => Reference.gradient G (P.phi i)

private def flipX : Fin 3 → ℝ := ![1, -1, -1]
private def flipZ : Fin 3 → ℝ := ![-1, -1, 1]

private theorem round_x (p : Space) (i : Fin 3) :
    Budgets.round (Generator.reciprocal.homeomorph p) i = flipX i * Budgets.round p i := by
  have h := congrArg Subtype.val (SphereGeneratorAction.actual_action .reciprocal p)
  change (SphereMarking.surface (Generator.reciprocal.homeomorph p)).val =
    SphereGeneratorAction.ambient .reciprocal (SphereMarking.surface p).val at h
  unfold Budgets.round
  rw [h]
  fin_cases i <;> simp [flipX, SphereGeneratorAction.ambient]

private theorem round_z (p : Space) (i : Fin 3) :
    Budgets.round (Generator.negation.homeomorph p) i = flipZ i * Budgets.round p i := by
  have h := congrArg Subtype.val (SphereGeneratorAction.actual_action .negation p)
  change (SphereMarking.surface (Generator.negation.homeomorph p)).val =
    SphereGeneratorAction.ambient .negation (SphereMarking.surface p).val at h
  unfold Budgets.round
  rw [h]
  fin_cases i <;> simp [flipZ, SphereGeneratorAction.ambient]

private theorem round_cycle (p : Space) (i : Fin 3) :
    Budgets.round (Generator.cycle.homeomorph p) i = Budgets.round p (i + 2) := by
  have h := congrArg Subtype.val (SphereGeneratorAction.actual_action .cycle p)
  change (SphereMarking.surface (Generator.cycle.homeomorph p)).val =
    SphereGeneratorAction.ambient .cycle (SphereMarking.surface p).val at h
  unfold Budgets.round
  rw [h]
  fin_cases i <;> rfl

private theorem phi_x (P : Inputs.Frame G A) (p : Space) (i : Fin 3) :
    P.phi i (Generator.reciprocal.homeomorph p) = flipX i * P.phi i p := by
  rw [P.rotation]
  fin_cases i <;> norm_num [SphereGeneratorAction.matrix, Octahedral.turnX,
    Fin.sum_univ_three, flipX]

private theorem phi_z (P : Inputs.Frame G A) (p : Space) (i : Fin 3) :
    P.phi i (Generator.negation.homeomorph p) = flipZ i * P.phi i p := by
  rw [P.rotation]
  fin_cases i <;> norm_num [SphereGeneratorAction.matrix, Octahedral.turnZ,
    Fin.sum_univ_three, flipZ]

private theorem phi_cycle (P : Inputs.Frame G A) (p : Space) (i : Fin 3) :
    P.phi i (Generator.cycle.homeomorph p) = P.phi (i + 2) p := by
  rw [P.rotation]
  fin_cases i <;> norm_num [SphereGeneratorAction.matrix, Octahedral.cycle, Fin.sum_univ_three]

private theorem col_inner (P : Inputs.Frame G A) (i j : Fin 3) (p : Space) :
    columnPair P i j p = 8 * inner ℝ (dϕ P i p) (dϕ P j p) + 3 * (P.phi i p * P.phi j p) := by
  simp only [columnPair, Inputs.gradPair, Complex.inner, Complex.star_def, Complex.mul_re,
    Complex.conj_re, Complex.conj_im]
  ring

private theorem column_flip (P : Inputs.Frame G A) (g : Generator) (s : Fin 3 → ℝ)
    (hPhi : ∀ p k, P.phi k (g.homeomorph p) = s k * P.phi k p)
    (i j : Fin 3) :
    ∀ᵐ p ∂μ, columnPair P i j (g.homeomorph p) = s i * s j * columnPair P i j p := by
  obtain ⟨R, ch, hVal, _, _, hMap, _, hCov, _⟩ :=
    GeneratorBeltramiAction.generator_beltrami_change G A g
  obtain ⟨_, _, _, D, _, hD⟩ := T3NativeH1Coefficient.quotient_admission G A
  have hVal' (u : H) : (val (R u) : Space → ℝ) =ᵐ[μ] fun p => val u (ch.map p) := by
    filter_upwards [hVal u] with p hp
    simpa only [hMap p] using hp
  have hPhi' (k : Fin 3) (p : Space) : P.phi k (ch.map p) = s k * P.phi k p := by
    rw [hMap, hPhi]
  have hg := JoinBetaCovarianceGradient.frame_pair_transport P ch R D hD (hCov D hD)
    hVal' i j i j (s i) (s j) (hPhi' i) (hPhi' j)
  filter_upwards [hg] with p hp
  rw [hMap p] at hp
  simp only [columnPair, hp, hPhi]
  ring

private theorem unmarked_flip (P : Inputs.Frame G A) (g : Generator) (s : Fin 3 → ℝ)
    (hc : ∀ i j, ∀ᵐ p ∂μ, columnPair P i j (g.homeomorph p) = s i * s j * columnPair P i j p)
    (i j : Fin 3) : unmarkedMoment P i j = s i * s j * unmarkedMoment P i j := by
  let f := fun p => Inputs.S G p * columnPair P i j p
  have hP := T3NativeTrialLaws.generator_measurePreserving G g
  calc
    _ = ∫ p, f (g.homeomorph p) ∂μ :=
      (hP.integral_comp g.homeomorph.measurableEmbedding f).symm
    _ = ∫ p, (s i * s j) * f p ∂μ := by
      apply integral_congr_ae
      filter_upwards [hc i j, JoinBetaCovarianceScalar.S_generator A g] with p hC hS
      simp only [f, hS, hC]
      ring
    _ = _ := integral_const_mul _ _

private theorem weighted_flip (P : Inputs.Frame G A) (g : Generator) (s : Fin 3 → ℝ)
    (hround : ∀ p k, Budgets.round (g.homeomorph p) k = s k * Budgets.round p k)
    (hc : ∀ i j, ∀ᵐ p ∂μ, columnPair P i j (g.homeomorph p) = s i * s j * columnPair P i j p)
    (a b i j : Fin 3) :
    roundMoment P a b i j = (s a * s b * s i * s j) * roundMoment P a b i j := by
  let f := fun p => Inputs.S G p * Budgets.round p a * Budgets.round p b * columnPair P i j p
  have hP := T3NativeTrialLaws.generator_measurePreserving G g
  calc
    _ = ∫ p, f (g.homeomorph p) ∂μ :=
      (hP.integral_comp g.homeomorph.measurableEmbedding f).symm
    _ = ∫ p, (s a * s b * s i * s j) * f p ∂μ := by
      apply integral_congr_ae
      filter_upwards [hc i j, JoinBetaCovarianceScalar.S_generator A g] with p hC hS
      simp only [f, hS, hround, hC]
      ring
    _ = _ := integral_const_mul _ _

private theorem weighted_cycle (P : Inputs.Frame G A) (a b i j : Fin 3) :
    roundMoment P a b i j = roundMoment P (a + 2) (b + 2) (i + 2) (j + 2) := by
  let F := Generator.cycle.homeomorph
  let f := fun p => Inputs.S G p * Budgets.round p a * Budgets.round p b * columnPair P i j p
  calc
    _ = ∫ p, f (F p) ∂μ :=
      ((T3NativeTrialLaws.generator_measurePreserving G .cycle).integral_comp
        F.measurableEmbedding f).symm
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [JoinBetaCovarianceScalar.S_generator A .cycle,
        JoinBetaCovarianceGradient.gradient_cycle P i j] with p hs hg
      simp only [f, F, hs, round_cycle, columnPair, hg, phi_cycle]

private theorem unmarked_zero (P : Inputs.Frame G A) (i j : Fin 3) (hij : i ≠ j) :
    unmarkedMoment P i j = 0 := by
  have hs : flipX i * flipX j = -1 ∨ flipZ i * flipZ j = -1 := by
    fin_cases i <;> fin_cases j
    all_goals
      first
      | exact (hij rfl).elim
      | norm_num [flipX, flipZ]
  rcases hs with hx | hz
  · have h := unmarked_flip P .reciprocal flipX (column_flip P .reciprocal flipX (phi_x P)) i j
    rw [hx] at h
    linarith only [h]
  · have h := unmarked_flip P .negation flipZ (column_flip P .negation flipZ (phi_z P)) i j
    rw [hz] at h
    linarith only [h]

private theorem negative_four (a b i j : Fin 3) (hij : i ≠ j)
    (hm : ¬ ((a = i ∧ b = j) ∨ (a = j ∧ b = i))) :
    flipX a * flipX b * flipX i * flipX j = -1 ∨
      flipZ a * flipZ b * flipZ i * flipZ j = -1 := by
  fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b
  all_goals
    first
    | exact (hij rfl).elim
    | exact (hm (Or.inl ⟨rfl, rfl⟩)).elim
    | exact (hm (Or.inr ⟨rfl, rfl⟩)).elim
    | norm_num [flipX, flipZ]

private theorem round_cancel (P : Inputs.Frame G A) (a b i j : Fin 3)
    (hn : flipX a * flipX b * flipX i * flipX j = -1 ∨
      flipZ a * flipZ b * flipZ i * flipZ j = -1) :
    roundMoment P a b i j = 0 := by
  rcases hn with hx | hz
  · have h := weighted_flip P .reciprocal flipX round_x
      (column_flip P .reciprocal flipX (phi_x P)) a b i j
    rw [hx] at h
    linarith only [h]
  · have h := weighted_flip P .negation flipZ round_z
      (column_flip P .negation flipZ (phi_z P)) a b i j
    rw [hz] at h
    linarith only [h]

private theorem round_ab_comm (P : Inputs.Frame G A) (a b i j : Fin 3) :
    roundMoment P a b i j = roundMoment P b a i j := by
  unfold roundMoment
  apply integral_congr_ae
  exact ae_of_all _ fun p => by ring

private theorem round_ij_comm (P : Inputs.Frame G A) (a b i j : Fin 3) :
    roundMoment P a b i j = roundMoment P a b j i := by
  unfold roundMoment
  apply integral_congr_ae
  exact ae_of_all _ fun p => by
    simp only [col_inner, real_inner_comm (dϕ P i p) (dϕ P j p)]
    ring

private theorem matched_round (P : Inputs.Frame G A) (i j : Fin 3) (hij : i ≠ j) :
    roundMoment P i j i j = -Budgets.beta P := by
  let F := fun a b => roundMoment P a b a b
  have hC (a b : Fin 3) : F a b = F (a + 2) (b + 2) := weighted_cycle P a b a b
  have hflip : F 1 0 = F 0 1 :=
    (round_ab_comm P 1 0 1 0).trans (round_ij_comm P 0 1 1 0)
  have hbase : F 0 1 = -Budgets.beta P := by
    simp only [F, roundMoment, Budgets.beta, neg_neg]
    apply integral_congr_ae
    exact ae_of_all _ fun p => by unfold columnPair; ring
  trans F 0 1
  · change F i j = F 0 1
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · rfl
    · exact (hC 0 2).trans ((hC 2 1).trans hflip)
    · exact hflip
    · exact (hij rfl).elim
    · exact hC 1 2
    · exact (hC 2 0).trans (hC 1 2)
    · exact (hC 2 1).trans hflip
    · exact (hij rfl).elim
  · exact hbase

private theorem off_round (P : Inputs.Frame G A) (i j : Fin 3) (hij : i ≠ j) (a b : Fin 3) :
    roundMoment P a b i j =
      if (a = i ∧ b = j) ∨ (a = j ∧ b = i) then -Budgets.beta P else 0 := by
  split
  · rename_i h
    rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · rw [ha, hb]
      exact matched_round P i j hij
    · rw [ha, hb]
      exact (round_ab_comm P j i i j).trans (matched_round P i j hij)
  · rename_i h
    exact round_cancel P a b i j (negative_four a b i j hij h)

private theorem multiply_weight {f g : Space → ℝ} (hf : MemLp f ∞ μ) (hg : Integrable g μ) :
    Integrable (fun p => f p * g p) μ :=
  hg.mul_of_top_right hf

private theorem weighted_column_integrable (P : Inputs.Frame G A) (inp : Inputs.Bounds P) (i j : Fin 3) :
    Integrable (fun p => Inputs.S G p * columnPair P i j p) μ := by
  have hg := JoinBeta.grad_integrable P i j
  have hm := JoinFrameIntegrability.phi_mul_integrable P i j
  exact multiply_weight (JoinBeta.S_top P inp) ((hg.const_mul 2).add (hm.const_mul 3))

private theorem unmarked_trace (P : Inputs.Frame G A) (inp : Inputs.Bounds P) :
    (∑ i, unmarkedMoment P i i) = 3 * Budgets.leading P := by
  have hs := JoinBeta.S_top P inp
  have hg (i : Fin 3) := multiply_weight hs (JoinBeta.grad_integrable P i i)
  have hm (i : Fin 3) := multiply_weight hs
    (JoinFrameIntegrability.phi_mul_integrable P i i)
  have hG : Integrable (fun p => Inputs.S G p * Inputs.gradSquare P p) μ := by
    simpa only [Inputs.gradSquare, Finset.mul_sum] using
      (integrable_finsetSum Finset.univ fun (i : Fin 3) _ => hg i)
  have hF : Integrable (fun p => Inputs.S G p * Inputs.F P p) μ := by
    simpa only [Inputs.F, Finset.mul_sum, pow_two] using
      (integrable_finsetSum Finset.univ fun (i : Fin 3) _ => hm i)
  calc
    _ = ∫ p, ∑ i, Inputs.S G p * columnPair P i i p ∂μ :=
      (integral_finsetSum _ fun i _ => weighted_column_integrable P inp i i).symm
    _ = ∫ p, 2 * (Inputs.S G p * Inputs.gradSquare P p) +
        3 * (Inputs.S G p * Inputs.F P p) ∂μ := by
      apply integral_congr_ae
      exact ae_of_all _ fun p => by
        simp only [Inputs.gradSquare, Inputs.F, Fin.sum_univ_three, columnPair]
        ring
    _ = _ := by
      rw [integral_add (hG.const_mul 2) (hF.const_mul 3), integral_const_mul, integral_const_mul]
      unfold Budgets.leading Inputs.D Inputs.J
      ring

private theorem round_sum (P : Inputs.Frame G A) (inp : Inputs.Bounds P) (i : Fin 3) :
    (∑ a, roundMoment P a a i i) = unmarkedMoment P i i := by
  have hI (a : Fin 3) : Integrable
      (fun p => Inputs.S G p * Budgets.round p a * Budgets.round p a * columnPair P i i p) μ := by
    refine (((weighted_column_integrable P inp i i).mul_of_top_right
      (JoinBeta.round_top (G := G) a)).mul_of_top_right (JoinBeta.round_top (G := G) a)).congr ?_
    exact ae_of_all _ fun p => by simp only [Pi.mul_apply]; ring
  calc
    _ = ∫ p, ∑ a, Inputs.S G p * Budgets.round p a * Budgets.round p a * columnPair P i i p ∂μ :=
      (integral_finsetSum _ fun a _ => hI a).symm
    _ = _ := by
      apply integral_congr_ae
      exact ae_of_all _ fun p => by
        simp only [Fin.sum_univ_three]
        have h := JoinBeta.round_unit p
        linear_combination (Inputs.S G p * columnPair P i i p) * h

private theorem round_trace_diag (P : Inputs.Frame G A) (inp : Inputs.Bounds P) (a : Fin 3) :
    (∑ i, roundMoment P a a i i) = Budgets.leading P := by
  let d (k : Fin 3) := ∑ i, roundMoment P k k i i
  have hc (k : Fin 3) : d k = d (k + 2) := by
    simp only [d, Fin.sum_univ_three]
    rw [weighted_cycle P k k 0 0, weighted_cycle P k k 1 1, weighted_cycle P k k 2 2]
    change roundMoment P (k + 2) (k + 2) 2 2 + roundMoment P (k + 2) (k + 2) 0 0 +
        roundMoment P (k + 2) (k + 2) 1 1 =
      roundMoment P (k + 2) (k + 2) 0 0 + roundMoment P (k + 2) (k + 2) 1 1 +
        roundMoment P (k + 2) (k + 2) 2 2
    ring
  have ht : (∑ k, d k) = 3 * Budgets.leading P := by
    change (∑ k, ∑ i, roundMoment P k k i i) = _
    rw [Finset.sum_comm]
    simp only [round_sum P inp, unmarked_trace P inp]
  have h₁ := hc 1
  have h₂ := hc 2
  change d 1 = d 0 at h₁
  change d 2 = d 1 at h₂
  rw [Fin.sum_univ_three] at ht
  change d a = _
  fin_cases a
  · change d 0 = _
    linarith only [h₁, h₂, ht]
  · change d 1 = _
    linarith only [h₁, h₂, ht]
  · change d 2 = _
    linarith only [h₁, h₂, ht]

private theorem round_trace_off (P : Inputs.Frame G A) (a b : Fin 3) (hab : a ≠ b) :
    (∑ i, roundMoment P a b i i) = 0 := by
  apply Finset.sum_eq_zero
  intro i _
  apply round_cancel
  fin_cases a <;> fin_cases b <;> fin_cases i
  all_goals
    first
    | exact (hab rfl).elim
    | norm_num [flipX, flipZ]

/-- The four moment laws in KY on the literal native columns.
The cycle identifies the surviving coefficients. The two half turns force the
others to vanish. The unit round column identifies the diagonal sum. -/
theorem directionalMoments (P : Inputs.Frame G A) (inp : Inputs.Bounds P) :
    DirectionalMoments P := by
  refine ⟨unmarked_trace P inp, unmarked_zero P, ?_, off_round P⟩
  intro a b
  by_cases h : a = b
  · subst b
    simpa only [if_pos rfl, if_true] using round_trace_diag P inp a
  · simpa only [if_neg h] using round_trace_off P a b h

end Bolza.KYBall.JoinLeadingMoments
