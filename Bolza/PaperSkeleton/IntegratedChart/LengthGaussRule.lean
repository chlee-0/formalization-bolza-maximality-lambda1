/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.IntegratedChart.LengthFiniteEnergy
import Bolza.KYBall.KYNativeZQuadrature
import Bolza.KYFiniteReplay.Analytic

/-! The length energy as a finite sum. With one bound for the analytic extension in each variable and piece, `lengthSum bolza H` is the product Gauss sum of
the integrand `Program.q` of the block program, up to the error of the rule. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.IntegratedChart.LengthMap
open Set MeasureTheory ThinPartVertexGaussTensor KYBall.KYNativeZQuadrature

theorem q_continuousOn (H : HalfLengths) (s : Option (Fin 3)) : ContinuousOn (Program.q H.len s) closedSq := by
  have w : Continuous (HalfLengths.ω s) := by cases s; exacts [continuous_fst, continuous_const]
  exact (w.continuousOn.mul ((HalfLengths.num_continuousOn bolza H s).sub (continuousOn_const.mul (bolza.J_continuousOn s)))).congr
    fun _ hx => program_q H s hx

/-- The set integral over the open square is the iterated integral of the rule. -/
theorem integral_tensor {f : ℝ × ℝ → ℝ} (hf : ContinuousOn f closedSq) : ∫ x in openSq, f x = tensorIntegral f 0 1 0 1 := by
  have e : (openSq : Set (ℝ × ℝ)) =ᵐ[volume] closedSq := Measure.set_prod_ae_eq Ioo_ae_eq_Icc Ioo_ae_eq_Icc
  rw [setIntegral_congr_set e, Measure.volume_eq_prod, setIntegral_prod _ (by rw [← Measure.volume_eq_prod]; exact hf.integrableOn_compact sq_compact),
    tensorIntegral, intervalIntegral.integral_of_le zero_le_one, integral_Icc_eq_integral_Ioc]
  refine integral_congr_ae (Filter.Eventually.of_forall fun r => ?_)
  change ∫ v in Icc 0 1, f (r, v) = ∫ v in (0 : ℝ)..1, f (r, v)
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Icc_eq_integral_Ioc]

/-- The product Gauss sum of the integrand of the program over the four pieces. -/
def programRule (l : Fin 3 → ℝ) {m n : ℕ} (Q : Rule m) (T : Rule n) : ℝ :=
  ∑ s, tensorRule (Program.q l s) 0 1 0 1 m n Q.nodes Q.weights T.nodes T.weights

theorem programRule_eq (l : Fin 3 → ℝ) {m n : ℕ} (Q : Rule m) (T : Rule n) :
    programRule l Q T = ∑ s, ∑ i, ∑ j, Q.weights i / 2 * (T.weights j / 2) * Program.q l s ((1 + Q.nodes i) / 2, (1 + T.nodes j) / 2) := by
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [tensorRule, quadrature, ThinPartVertexGaussModes.rule, affine, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [show (1 - 0) / 2 * Q.nodes i + (0 + 1) / 2 = (1 + Q.nodes i) / 2 by ring, show (1 - 0) / 2 * T.nodes j + (0 + 1) / 2 = (1 + T.nodes j) / 2 by ring]
  ring

/-- **The length energy is the finite sum up to the error of eight slice bounds.** `A s` is the bound for complex `r`, `B s` for complex `v`. -/
theorem lengthSum_rule (H : HalfLengths) {m n : ℕ} (Q : Rule m) (T : Rule n) {ρ σ : ℝ} (hρ : 1 < ρ) (hσ : 1 < σ) {A B : Option (Fin 3) → ℝ}
    (hA : ∀ s, 0 ≤ A s) (hB : ∀ s, 0 ≤ B s) (Sr : ∀ s, ∀ v ∈ Icc (0 : ℝ) 1, Slice (fun r => Program.q H.len s (r, v)) ρ (A s))
    (Sv : ∀ s, ∀ r ∈ Icc (0 : ℝ) 1, Slice (fun v => Program.q H.len s (r, v)) σ (B s)) :
    |lengthSum bolza H - programRule H.len Q T| ≤ sliceError m ρ (∑ s, A s) + sliceError n σ (∑ s, B s) := by
  have add (n : ℕ) (ρ : ℝ) (M : Option (Fin 3) → ℝ) : sliceError n ρ (∑ s, M s) = ∑ s, sliceError n ρ (M s) := by
    simp only [sliceError, Finset.mul_sum, Finset.sum_mul, Finset.sum_div]
  have e : lengthSum bolza H = ∑ s, tensorIntegral (Program.q H.len s) 0 1 0 1 := by
    rw [← program_energy]; exact Finset.sum_congr rfl fun s _ => integral_tensor (q_continuousOn H s)
  rw [e, programRule, ← Finset.sum_sub_distrib, add, add, ← Finset.sum_add_distrib]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ =>
    square_error (Program.q H.len s) (q_continuousOn H s) Q T hρ hσ (hA s) (hB s) (Sr s) (Sv s))

/-- The form for one block: order 18, both ellipses with `ρ = 2`, and `17812` for the sum of the eight bounds give an error below `10⁻⁶`. -/
theorem lengthSum_le_of_rule (H : HalfLengths) (Q : Rule 18) {A B : Option (Fin 3) → ℝ}
    (hA : ∀ s, 0 ≤ A s) (hB : ∀ s, 0 ≤ B s) (Sr : ∀ s, ∀ v ∈ Icc (0 : ℝ) 1, Slice (fun r => Program.q H.len s (r, v)) 2 (A s))
    (Sv : ∀ s, ∀ r ∈ Icc (0 : ℝ) 1, Slice (fun v => Program.q H.len s (r, v)) 2 (B s)) (hM : ∑ s, A s + ∑ s, B s ≤ 17812)
    {E : ℝ} (hE : programRule H.len Q Q ≤ E - 1 / 1000000) : lengthSum bolza H ≤ E := by
  have h := (abs_le.mp (lengthSum_rule H Q Q one_lt_two one_lt_two hA hB Sr Sv)).2
  have e : sliceError 18 2 (∑ s, A s) + sliceError 18 2 (∑ s, B s) = 32 / 45 * (∑ s, A s + ∑ s, B s) / 4 ^ 17 := by
    simp only [sliceError]; norm_num; ring
  rw [e] at h
  have : 32 / 45 * (∑ s, A s + ∑ s, B s) / 4 ^ 17 ≤ 1 / 1000000 := by
    rw [div_le_iff₀ (by norm_num)]
    exact (mul_le_mul_of_nonneg_left hM (by norm_num)).trans (by norm_num)
  linarith

/-- Order 23 on both axes permits a larger combined slice bound for the
same quadrature margin. The bound concerns the exact analytic slices. -/
theorem lengthSum_le_of_rule23 (H : HalfLengths) (Q : Rule 23)
    {A B : Option (Fin 3) → ℝ} (hA : ∀ s, 0 ≤ A s) (hB : ∀ s, 0 ≤ B s)
    (Sr : ∀ s, ∀ v ∈ Icc (0 : ℝ) 1, Slice (fun r => Program.q H.len s (r, v)) 2 (A s))
    (Sv : ∀ s, ∀ r ∈ Icc (0 : ℝ) 1, Slice (fun v => Program.q H.len s (r, v)) 2 (B s))
    (hM : ∑ s, A s + ∑ s, B s ≤ 77309411328 / 3125)
    {E : ℝ} (hE : programRule H.len Q Q ≤ E - 1 / 1000000) :
    lengthSum bolza H ≤ E := by
  have h := (abs_le.mp (lengthSum_rule H Q Q one_lt_two one_lt_two hA hB Sr Sv)).2
  have e : sliceError 23 2 (∑ s, A s) + sliceError 23 2 (∑ s, B s) =
      32 / 45 * (∑ s, A s + ∑ s, B s) / 4 ^ 22 := by
    simp only [sliceError]
    norm_num
    ring
  rw [e] at h
  have hErr : 32 / 45 * (∑ s, A s + ∑ s, B s) / 4 ^ 22 ≤ 1 / 1000000 := by
    rw [div_le_iff₀ (by norm_num)]
    exact (mul_le_mul_of_nonneg_left hM (by norm_num)).trans (by norm_num)
  linarith

set_option maxHeartbeats 800000 in
open KYFiniteReplay.Analytic in
/-- Supply the length-energy inequality used by a block enclosure.
The finite sum and its margin use the exact `q` coefficients of the block. -/
theorem lengthEnergy_le_eval_of_rule23 (Q : Rule 23) (block : Block)
    (l : Theta.Lengths) (a : Coefficients) (hl : ∀ i, l.val i ≤ 3.51)
    {A B : Option (Fin 3) → ℝ} (hA : ∀ s, 0 ≤ A s) (hB : ∀ s, 0 ≤ B s)
    (Sr : ∀ s, ∀ v ∈ Icc (0 : ℝ) 1, Slice (fun r => Program.q l.val s (r, v)) 2 (A s))
    (Sv : ∀ s, ∀ r ∈ Icc (0 : ℝ) 1, Slice (fun v => Program.q l.val s (r, v)) 2 (B s))
    (hM : ∑ s, A s + ∑ s, B s ≤ 77309411328 / 3125)
    (hRule : programRule l.val Q Q ≤ eval a.q (block.xi l) - 1 / 1000000) :
    lengthEnergy l.val ≤ eval a.q (block.xi l) := by
  let H := ofLen l.val l.property hl
  have hLen : H.len = l.val := ofLen_len l.val l.property hl
  have hr : ∀ s, ∀ v ∈ Icc (0 : ℝ) 1, Slice (fun r => Program.q H.len s (r, v)) 2 (A s) := by
    rw [hLen]
    exact Sr
  have hv : ∀ s, ∀ r ∈ Icc (0 : ℝ) 1, Slice (fun v => Program.q H.len s (r, v)) 2 (B s) := by
    rw [hLen]
    exact Sv
  have hs : programRule H.len Q Q ≤ eval a.q (block.xi l) - 1 / 1000000 := by
    rw [hLen]
    exact hRule
  exact (lengthEnergy_eq l.val l.property hl).le.trans
    (lengthSum_le_of_rule23 H Q hA hB hr hv hM hs)

end Bolza.PaperSkeleton.IntegratedChart.LengthMap

#print axioms Bolza.PaperSkeleton.IntegratedChart.LengthMap.q_continuousOn
#print axioms Bolza.PaperSkeleton.IntegratedChart.LengthMap.integral_tensor
#print axioms Bolza.PaperSkeleton.IntegratedChart.LengthMap.programRule_eq
#print axioms Bolza.PaperSkeleton.IntegratedChart.LengthMap.lengthSum_rule
#print axioms Bolza.PaperSkeleton.IntegratedChart.LengthMap.lengthSum_le_of_rule
#print axioms Bolza.PaperSkeleton.IntegratedChart.LengthMap.lengthSum_le_of_rule23
#print axioms Bolza.PaperSkeleton.IntegratedChart.LengthMap.lengthEnergy_le_eval_of_rule23
