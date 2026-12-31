/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.BetaIntegral
import Bolza.KYBall.Budgets
import Bolza.KYBall.JoinFrameIntegrability
import Bolza.T3NativeH1Coefficient

noncomputable section

namespace Bolza.KYBall.JoinBeta

open GluedCurve MeasureTheory Metric WPNativeBolzaEvaluation
open scoped BigOperators ENNReal InnerProductSpace

variable {G : Geometry} {A : ThinPartAmbientL2.Cover G.group G.disjoint}

local notation "μ" => BolzaSpectralInput.nativeVolume G

/-- KY's scaled gradient and scalar column in the selected orthonormal frame.
The selected coefficient is half the complex gradient. -/
def column (P : Inputs.Frame G A) (p : Space) (i : Fin 3) : EuclideanSpace ℝ (Fin 3) :=
  let z := Reference.gradient G (P.phi i) p
  WithLp.toLp 2 ![Real.sqrt 8 * z.re, Real.sqrt 8 * z.im, Real.sqrt 3 * P.phi i p]

theorem column_inner (P : Inputs.Frame G A) (p : Space) (i j : Fin 3) :
    inner ℝ (column P p i) (column P p j) =
      2 * Inputs.gradPair G (P.phi i) (P.phi j) p + 3 * P.phi i p * P.phi j p := by
  let a := Reference.gradient G (P.phi i) p
  let b := Reference.gradient G (P.phi j) p
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_three]
  change (Real.sqrt 8 * b.re) * (Real.sqrt 8 * a.re) +
      (Real.sqrt 8 * b.im) * (Real.sqrt 8 * a.im) +
      (Real.sqrt 3 * P.phi j p) * (Real.sqrt 3 * P.phi i p) =
    2 * Inputs.gradPair G (P.phi i) (P.phi j) p + 3 * P.phi i p * P.phi j p
  have h8 := Real.sq_sqrt (by norm_num : 0 ≤ (8 : ℝ))
  have h3 := Real.sq_sqrt (by norm_num : 0 ≤ (3 : ℝ))
  simp only [Inputs.gradPair, Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  change _ = 2 * (4 * (a.re * b.re - a.im * (-b.im))) + 3 * P.phi i p * P.phi j p
  linear_combination (a.re * b.re + a.im * b.im) * h8 + (P.phi i p * P.phi j p) * h3

theorem round_unit (p : Space) :
    Budgets.round p 0 ^ 2 + Budgets.round p 1 ^ 2 + Budgets.round p 2 ^ 2 = 1 := by
  have hs : ‖(SphereMarking.surface p).val‖ = 1 :=
    mem_sphere_zero_iff_norm.mp (SphereMarking.surface p).property
  have hsum : (∑ i : Fin 3, Budgets.round p i ^ 2) = 1 := by
    calc
      _ = ‖(SphereMarking.surface p).val‖ ^ 2 :=
        (EuclideanSpace.real_norm_sq_eq (SphereMarking.surface p).val).symm
      _ = 1 := by rw [hs, one_pow]
  simpa only [Fin.sum_univ_three] using hsum

private theorem integral_three {f g h : Space → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) (hh : Integrable h μ) :
    (∫ p, f p + g p + h p ∂μ) = (∫ p, f p ∂μ) + (∫ p, g p ∂μ) + (∫ p, h p ∂μ) := by
  have hfg : (∫ p, (f + g) p ∂μ) = (∫ p, f p ∂μ) + (∫ p, g p ∂μ) :=
    integral_add hf hg
  calc
    _ = (∫ p, (f + g) p ∂μ) + (∫ p, h p ∂μ) := integral_add (hf.add hg) hh
    _ = _ := congrArg (fun z : ℝ => z + (∫ p, h p ∂μ)) hfg

private theorem column_mass_eq (P : Inputs.Frame G A)
    (hA : ∀ i j, Integrable (BetaIntegral.weightedSquare (Inputs.S G) Budgets.round (column P) i j) μ)
    (hperm : BetaIntegral.PermutationMoments μ (Inputs.S G) Budgets.round (column P))
    (j : Fin 3) :
    (∫ p, Inputs.S G p * ‖column P p j‖ ^ 2 ∂μ) =
      2 * (∫ p, BetaIntegral.weightedSquare (Inputs.S G) Budgets.round (column P) 0 1 p ∂μ) +
        (∫ p, BetaIntegral.weightedSquare (Inputs.S G) Budgets.round (column P) 0 0 p ∂μ) := by
  let a := BetaIntegral.weightedSquare (Inputs.S G) Budgets.round (column P)
  have hsum :
      (∫ p, Inputs.S G p * ‖column P p j‖ ^ 2 ∂μ) = ∫ p, a 0 j p + a 1 j p + a 2 j p ∂μ := by
    apply integral_congr_ae
    exact ae_of_all _ fun p => by
      simp only [a, BetaIntegral.weightedSquare, BetaPointwise.squareTerm]
      have hn := round_unit p
      linear_combination -(Inputs.S G p * ‖column P p j‖ ^ 2) * hn
  rw [hsum, integral_three (hA 0 j) (hA 1 j) (hA 2 j)]
  have hj : j = 0 ∨ j = 1 ∨ j = 2 := by
    fin_cases j
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  rcases hj with rfl | rfl | rfl
  · rw [hperm.offDiagonal 1 0 (by decide +kernel), hperm.offDiagonal 2 0 (by decide +kernel)]
    ring
  · rw [hperm.diagonal 1, hperm.offDiagonal 2 1 (by decide +kernel)]
    ring
  · rw [hperm.offDiagonal 0 2 (by decide +kernel), hperm.offDiagonal 1 2 (by decide +kernel),
      hperm.diagonal 2]
    ring

theorem grad_integrable (P : Inputs.Frame G A) (i j : Fin 3) :
    Integrable (Inputs.gradPair G (P.phi i) (P.phi j)) μ := by
  obtain ⟨_, hg, _, _⟩ := T3NativeH1Coefficient.quotient_admission G A
  have hraw (k : Fin 3) : MemLp (Reference.gradient G (P.phi k)) 2 μ :=
    MemLp.ae_eq (T3NativeH1Coefficient.smooth_raw_ae G A (P.phi k) (P.smooth k))
      (hg (Reference.lift G A (P.phi k) (P.smooth k)))
  have hprod := (hraw i).integrable_mul (hraw j).star
  unfold Inputs.gradPair
  simpa only [Function.comp_apply, Complex.reCLM_apply, Pi.mul_apply, Pi.star_apply] using (Complex.reCLM.integrable_comp hprod).const_mul 4

theorem S_top (P : Inputs.Frame G A) (inp : Inputs.Bounds P) :
    MemLp (Inputs.S G) ∞ μ := by
  have hS : Measurable (Inputs.S G) := by
    let f (i : Fin 3) (p : Space) := ‖Inputs.mu G i p‖ ^ 2
    have hi (i : Fin 3) : Measurable (f i) := by
      dsimp only [f]
      rw [Inputs.mu_eq_nativeMu]
      exact ((T3NativeAnalyticInputsBoundEq.measurable G (TraceQuadSlot.e i) 0).norm).pow_const 2
    change Measurable (fun p => ∑ i : Fin 3, f i p)
    simp only [Fin.sum_univ_three]
    change Measurable ((f 0 + f 1) + f 2)
    exact ((hi 0).add (hi 1)).add (hi 2)
  apply memLp_top_of_bound hS.aestronglyMeasurable (2 * (0.378 : ℝ) ^ 2)
  filter_upwards [inp.beltrami] with p hp
  have hnonneg : 0 ≤ Inputs.S G p :=
    Finset.sum_nonneg fun i _ => sq_nonneg ‖Inputs.mu G i p‖
  rwa [Real.norm_eq_abs, abs_of_nonneg hnonneg]

theorem round_top (i : Fin 3) : MemLp (fun p => Budgets.round p i) ∞ μ := by
  have hi : Continuous (fun p => Budgets.round p i) :=
    ((PiLp.continuous_apply (p := 2) (β := fun _ : Fin 3 => ℝ) i).comp
      continuous_subtypeVal).comp SphereMarking.surface_continuous
  apply memLp_top_of_bound hi.measurable.aestronglyMeasurable 1
  exact ae_of_all _ fun p => by
    rw [Real.norm_eq_abs]
    have hsum : (∑ j : Fin 3, Budgets.round p j ^ 2) = 1 := by
      simpa only [Fin.sum_univ_three] using round_unit p
    have hiSq : Budgets.round p i ^ 2 ≤ ∑ j : Fin 3, Budgets.round p j ^ 2 :=
      Finset.single_le_sum (fun j _ => sq_nonneg (Budgets.round p j)) (Finset.mem_univ i)
    apply abs_le_of_sq_le_sq _ zero_le_one
    simpa only [hsum, one_pow] using hiSq

private theorem column_inner_integrable (P : Inputs.Frame G A) (i j : Fin 3) :
    Integrable (fun p => inner ℝ (column P p i) (column P p j)) μ := by
  have hphi := JoinFrameIntegrability.phi_mul_integrable P i j
  refine (((grad_integrable P i j).const_mul 2).add (hphi.const_mul 3)).congr ?_
  exact ae_of_all _ fun p => by
    change 2 * Inputs.gradPair G (P.phi i) (P.phi j) p +
        3 * (P.phi i p * P.phi j p) = inner ℝ (column P p i) (column P p j)
    rw [column_inner]
    ring

private theorem square_integrable (P : Inputs.Frame G A) (inp : Inputs.Bounds P) (i j : Fin 3) :
    Integrable (BetaIntegral.weightedSquare (Inputs.S G) Budgets.round (column P) i j) μ := by
  have h := (((column_inner_integrable P j j).mul_of_top_right (round_top i)).mul_of_top_right
    (round_top i)).mul_of_top_right (S_top P inp)
  refine h.congr (ae_of_all _ fun p => ?_)
  simp only [BetaIntegral.weightedSquare, BetaPointwise.squareTerm, Pi.mul_apply,
    real_inner_self_eq_norm_sq]
  ring

private theorem cross_integrable (P : Inputs.Frame G A) (inp : Inputs.Bounds P) (i j : Fin 3) :
    Integrable (BetaIntegral.weightedCross (Inputs.S G) Budgets.round (column P) i j) μ := by
  have h := (((column_inner_integrable P i j).mul_of_top_right (round_top i)).mul_of_top_right
    (round_top j)).mul_of_top_right (S_top P inp)
  refine h.congr (ae_of_all _ fun p => ?_)
  simp only [BetaIntegral.weightedCross, BetaPointwise.crossTerm, Pi.mul_apply]
  ring

private theorem grad_trace_integrable (P : Inputs.Frame G A) (inp : Inputs.Bounds P) :
    Integrable (fun p => Inputs.S G p * Inputs.gradSquare P p) μ := by
  have h (i : Fin 3) := (grad_integrable P i i).mul_of_top_right (S_top P inp)
  refine (((h 0).add (h 1)).add (h 2)).congr (ae_of_all _ fun p => ?_)
  simp only [Pi.add_apply, Pi.mul_apply, Inputs.gradSquare, Fin.sum_univ_three]
  ring

private theorem mass_trace_integrable (P : Inputs.Frame G A) (inp : Inputs.Bounds P) :
    Integrable (fun p => Inputs.S G p * Inputs.F P p) μ := by
  have h (i : Fin 3) := (JoinFrameIntegrability.phi_mul_integrable P i i).mul_of_top_right (S_top P inp)
  refine (((h 0).add (h 1)).add (h 2)).congr (ae_of_all _ fun p => ?_)
  simp only [Pi.add_apply, Pi.mul_apply, Inputs.F, Fin.sum_univ_three]
  ring

private theorem mass_eq_leading (P : Inputs.Frame G A) (inp : Inputs.Bounds P)
    (hperm : BetaIntegral.PermutationMoments μ (Inputs.S G) Budgets.round (column P)) :
    BetaIntegral.mass μ (Inputs.S G) (column P) = Budgets.leading P := by
  let f (j : Fin 3) (p : Space) := Inputs.S G p * ‖column P p j‖ ^ 2
  have hf (j : Fin 3) : Integrable (f j) μ := by
    refine ((column_inner_integrable P j j).mul_of_top_right (S_top P inp)).congr
      (ae_of_all _ fun p => ?_)
    simp only [f, Pi.mul_apply, real_inner_self_eq_norm_sq]
  let M := BetaIntegral.mass μ (Inputs.S G) (column P)
  have hdiag (i : Fin 3) : (∫ p, f i p ∂μ) = M :=
    (column_mass_eq P (square_integrable P inp) hperm i).trans
      (column_mass_eq P (square_integrable P inp) hperm 0).symm
  have hsum : (∫ p, f 0 p + f 1 p + f 2 p ∂μ) =
      ∫ p, 2 * (Inputs.S G p * Inputs.gradSquare P p) + 3 * (Inputs.S G p * Inputs.F P p) ∂μ := by
    apply integral_congr_ae
    exact ae_of_all _ fun p => by
      simp only [f, ← real_inner_self_eq_norm_sq, column_inner, Inputs.gradSquare, Inputs.F,
        Fin.sum_univ_three]
      ring
  rw [integral_three (hf 0) (hf 1) (hf 2), hdiag 0, hdiag 1, hdiag 2,
    integral_add ((grad_trace_integrable P inp).const_mul 2) ((mass_trace_integrable P inp).const_mul 3),
    integral_const_mul, integral_const_mul] at hsum
  change M = Budgets.leading P
  unfold Budgets.leading Inputs.D Inputs.J
  linarith only [hsum]

private theorem cross_eq_beta (P : Inputs.Frame G A) :
    BetaIntegral.beta μ (Inputs.S G) Budgets.round (column P) = Budgets.beta P := by
  unfold BetaIntegral.beta Budgets.beta
  congr 1
  apply integral_congr_ae
  exact ae_of_all _ fun p => by
    simp only [BetaIntegral.weightedCross, BetaPointwise.crossTerm, column_inner]
    ring

/-- The two signed squares on the literal round X, Y pair. The remaining
upstream input is invariance of the three classes of permutation moments. -/
theorem beta_bounds_of_upstream (P : Inputs.Frame G A) (inp : Inputs.Bounds P)
    (hperm : BetaIntegral.PermutationMoments μ (Inputs.S G) Budgets.round (column P)) :
    Budgets.BetaBounds P := by
  have hS : ∀ᵐ p ∂μ, 0 ≤ Inputs.S G p :=
    ae_of_all μ fun p => Finset.sum_nonneg fun i _ => sq_nonneg ‖Inputs.mu G i p‖
  have h := BetaIntegral.beta_bounds (S := Inputs.S G) (ae_of_all μ round_unit) hS
    (square_integrable P inp) (cross_integrable P inp) hperm
  rw [mass_eq_leading P inp hperm, cross_eq_beta P] at h
  exact h

end Bolza.KYBall.JoinBeta
