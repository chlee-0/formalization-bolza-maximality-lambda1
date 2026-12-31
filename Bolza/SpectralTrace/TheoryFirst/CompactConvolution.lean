/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.SpectralTrace.AiUnfold
import Mathlib.MeasureTheory.Group.FundamentalDomain
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.Linarith

/-!
# Finite unfolding of compactly supported convolutions

An L² estimate gives absolute integrability of the product of two
kernel translates. If each factor is supported within radius `R`,
the convolution vanishes at distances greater than `2 * R`.

In a proper metric space a properly discontinuous isometric action
gives a finite convolution window over a bounded region.
The change of index `δ = γ⁻¹ * η` fixes the product `η`.
With a finite kernel window, each trace term unfolds over the fundamental domain.
-/

noncomputable section
set_option autoImplicit false

namespace Bolza.SpectralTrace.TheoryFirst.CompactConvolution

open MeasureTheory Set TwistedKernel
open scoped BigOperators

variable {X : Type*} [MetricSpace X] [MeasurableSpace X]

/-- Scalar convolution before radiality in the two endpoints is proved. -/
def convolution (μ : Measure X) (k : ℝ → ℂ) (z w : X) : ℂ :=
  ∫ u, k (dist z u) * k (dist u w) ∂μ

/-- An elementary L² × L² → L¹ bound supplies absolute integrability.
The majorant is `(‖f‖² + ‖g‖²) / 2`; no continuity of `k` at zero is needed. -/
theorem integrable_mul_of_memLp_two {μ : Measure X} {f g : X → ℂ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun u => f u * g u) μ := by
  have hf2 : Integrable (fun u => ‖f u‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf
  have hg2 : Integrable (fun u => ‖g u‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mp hg
  refine ((hf2.add hg2).div_const 2).mono'
    (hf.aestronglyMeasurable.mul hg.aestronglyMeasurable) ?_
  filter_upwards with u
  simp only [Pi.add_apply, norm_mul]
  nlinarith only [sq_nonneg (‖f u‖ - ‖g u‖)]

/-- The support doubles under convolution. This remains valid for a
logarithmically singular profile, because only the cutoff is used. -/
theorem convolution_eq_zero_of_two_mul_lt (μ : Measure X) (k : ℝ → ℂ)
    {R : ℝ} (hk : ∀ t : ℝ, R < t → k t = 0) {z w : X}
    (hzw : 2 * R < dist z w) : convolution μ k z w = 0 := by
  unfold convolution
  have hz (u : X) : k (dist z u) * k (dist u w) = 0 := by
    by_cases hzu : R < dist z u
    · rw [hk _ hzu, zero_mul]
    · have huw : R < dist u w := by
        have ht := dist_triangle z u w
        have hzu' := le_of_not_gt hzu
        linarith only [hzw, ht, hzu']
      rw [hk _ huw, mul_zero]
  simp only [hz, integral_zero]

section Group

variable {Γ : Type*} [Group Γ] [MulAction Γ X] [IsIsometricSMul Γ X]

/-- A common finite group window for the doubled support on a bounded
region. The conclusion concerns the two-point convolution itself; it does
not presume that it has already been expressed as a distance profile. -/
theorem finite_convolution_window [ProperSpace X] [ProperlyDiscontinuousSMul Γ X]
    (μ : Measure X) (k : ℝ → ℂ) {R : ℝ}
    (hk : ∀ t : ℝ, R < t → k t = 0)
    (F : Set X) (o : X) (B : ℝ) (hF : ∀ z ∈ F, dist o z ≤ B) :
    ∃ s : Finset Γ, ∀ z ∈ F, ∀ w ∈ F, ∀ η : Γ,
      convolution μ k z (η • w) ≠ 0 → η ∈ s := by
  classical
  have hfinite := finite_motions (Γ := Γ) o o (B + 2 * R + B)
  refine ⟨hfinite.toFinset, ?_⟩
  intro z hz w hw η hne
  apply hfinite.mem_toFinset.mpr
  change dist o (η • o) ≤ B + 2 * R + B
  have hzw : dist z (η • w) ≤ 2 * R := by
    by_contra hn
    exact hne (convolution_eq_zero_of_two_mul_lt μ k hk (lt_of_not_ge hn))
  have hw' : dist (η • w) (η • o) ≤ B := by
    rw [dist_smul, dist_comm]
    exact hF w hw
  linarith only [dist_triangle o z (η • w),
    dist_triangle o (η • w) (η • o), hF z hz, hzw, hw']

/-- The distance identity for `u = gamma • w` and `eta = gamma * delta`. -/
theorem dist_relabel (γ η : Γ) (u w : X) :
    dist u ((γ⁻¹ * η) • w) = dist (γ • u) (η • w) := by
  rw [← dist_smul γ u ((γ⁻¹ * η) • w)]
  simp only [mul_smul, smul_inv_smul]

/-- The product of two matrix summands has the single coefficient `χ eta`.
This fixes the left-action convention before any integral is rearranged. -/
theorem trace_summand_mul_relabel {ι : Type*} [Fintype ι] [DecidableEq ι]
    (χ : Γ →* Matrix.unitaryGroup ι ℂ) (k : ℝ → ℂ)
    (z u w : X) (γ η : Γ) :
    Matrix.trace (summand χ k z u γ * summand χ k u w (γ⁻¹ * η)) =
      (k (dist z (γ • u)) * k (dist (γ • u) (η • w))) *
        Matrix.trace (χ η).val := by
  have hχ : (χ γ).val * (χ (γ⁻¹ * η)).val = (χ η).val := by
    calc
      _ = (χ (γ * (γ⁻¹ * η))).val := by
        simp only [map_mul, Matrix.UnitaryGroup.mul_val]
      _ = _ := by rw [mul_inv_cancel_left]
  simp only [summand, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    hχ, Matrix.trace_smul, smul_eq_mul, dist_relabel]
  ring

variable [Countable Γ] [MeasurableConstSMul Γ X]
  {μ : Measure X} [SMulInvariantMeasure Γ X μ]

/-- Unfold one convolution coefficient over the actual `F`-tiling.
The right side is finite because the first kernel factor has a common
finite window. Only the honest geometric premise `IsFundamentalDomain`
and absolute integrability are used, not an assumed unfolding identity. -/
theorem convolution_eq_finset_cells (k : ℝ → ℂ)
    {F : Set X} (hF : MeasurableSet F) (hfund : IsFundamentalDomain Γ F μ)
    (s : Finset Γ) (z w : X) (η : Γ)
    (hwin : ∀ u ∈ F, ∀ γ : Γ, k (dist z (γ • u)) ≠ 0 → γ ∈ s)
    (hint : Integrable (fun u => k (dist z u) * k (dist u (η • w))) μ) :
    convolution μ k z (η • w) =
      ∑ γ ∈ s, ∫ u in F,
        k (dist z (γ • u)) * k (dist u ((γ⁻¹ * η) • w)) ∂μ := by
  classical
  unfold convolution
  rw [hfund.integral_eq_tsum'' _ hint]
  have hout (γ : Γ) (hγ : γ ∉ s) :
      (∫ u in F, k (dist z (γ • u)) * k (dist (γ • u) (η • w)) ∂μ) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_mem hF] with u hu
    have hz : k (dist z (γ • u)) = 0 := by
      by_contra hn
      exact hγ (hwin u hu γ hn)
    rw [hz, zero_mul, Pi.zero_apply]
  rw [tsum_eq_sum hout]
  apply Finset.sum_congr rfl
  intro γ hγ
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun u => by simp only [dist_relabel]

/-- Matrix-trace version of the finite unfolding of one `eta` coefficient.
Reassembling the complete double periodization and identifying orbital
integrals are deliberately left to subsequent theorems. -/
theorem convolution_trace_eq_finset_cells {ι : Type*} [Fintype ι] [DecidableEq ι]
    (χ : Γ →* Matrix.unitaryGroup ι ℂ) (k : ℝ → ℂ)
    {F : Set X} (hF : MeasurableSet F) (hfund : IsFundamentalDomain Γ F μ)
    (s : Finset Γ) (z w : X) (η : Γ)
    (hwin : ∀ u ∈ F, ∀ γ : Γ, k (dist z (γ • u)) ≠ 0 → γ ∈ s)
    (hint : Integrable (fun u => k (dist z u) * k (dist u (η • w))) μ) :
    convolution μ k z (η • w) * Matrix.trace (χ η).val =
      ∑ γ ∈ s, ∫ u in F,
        Matrix.trace (summand χ k z u γ * summand χ k u w (γ⁻¹ * η)) ∂μ := by
  rw [convolution_eq_finset_cells k hF hfund s z w η hwin hint, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro γ hγ
  simp_rw [trace_summand_mul_relabel, dist_relabel, integral_mul_const]

end Group
end Bolza.SpectralTrace.TheoryFirst.CompactConvolution
