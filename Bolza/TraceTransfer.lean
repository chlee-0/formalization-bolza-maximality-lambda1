/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.TestForms
public import Bolza.BilinearTransfer

@[expose] public section
noncomputable section
namespace Bolza.FormTransfer
open scoped InnerProductSpace
variable {U H n : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  [FiniteDimensional ℝ U] [CompleteSpace U]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [Fintype n] [DecidableEq n]
  (b : OrthonormalBasis n ℝ U) (V E : Submodule ℝ H) [E.HasOrthogonalProjection]
  (Q : U →ₗᵢ[ℝ] H)
  (hQ : ∀ x, Q x ∈ V) (hpres : ∀ v : V, E.starProjection (v : H) ∈ V)
  (q : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (Λ : ℝ)
  (hsym : ∀ u v, q u v = q v u)
  (heigen : ∀ (e v : V), (e : H) ∈ E → q e v = Λ * ⟪e, v⟫_ℝ)

/-- The trace budget sums the actual energy errors on the trial basis. -/
def traceBudget (γ ε M : ℝ) : ℝ := ∑ i, M *
  (Real.sqrt (polarEnergyBudget V Q hQ q Λ γ ε (b i)) *
      Real.sqrt (q (trial V Q hQ (b i)) (trial V Q hQ (b i))) +
    Real.sqrt (q (trial V Q hQ (b i)) (trial V Q hQ (b i))) *
      Real.sqrt (polarEnergyBudget V Q hQ q Λ γ ε (b i)) +
    Real.sqrt (polarEnergyBudget V Q hQ q Λ γ ε (b i)) *
      Real.sqrt (polarEnergyBudget V Q hQ q Λ γ ε (b i)))

include hsym heigen

/-- The constructed true-eigenspace map cancels the reference energy and mass
exactly, before any perturbation or remainder estimate is applied. -/
theorem normalized_reference_pairing (hleak : ‖Gram.leakageOperator E Q‖ < 1) (x y : U) :
    q (normalizedTrial b V E Q hQ hpres x) (normalizedTrial b V E Q hQ hpres y) =
      Λ * ⟪x, y⟫_ℝ := by
  rw [heigen _ _ (Orthonormalization.normalized_mem b E Q x)]
  congr 1
  change ⟪Orthonormalization.normalizedMap b E Q x,
    Orthonormalization.normalizedMap b E Q y⟫_ℝ = ⟪x, y⟫_ℝ
  exact (Orthonormalization.normalizedIsometry b E Q hleak).inner_map_map x y

omit hsym heigen in
theorem normalized_mass_pairing (hleak : ‖Gram.leakageOperator E Q‖ < 1) (x y : U) :
    innerₗ V (normalizedTrial b V E Q hQ hpres x) (normalizedTrial b V E Q hQ hpres y) =
      ⟪x, y⟫_ℝ := by
  change ⟪Orthonormalization.normalizedMap b E Q x,
    Orthonormalization.normalizedMap b E Q y⟫_ℝ = ⟪x, y⟫_ℝ
  exact (Orthonormalization.normalizedIsometry b E Q hleak).inner_map_map x y

theorem normalized_baseline_deficit (hleak : ‖Gram.leakageOperator E Q‖ < 1) :
    TestForms.matrix b (normalizedTrialLinearMap b V E Q hQ hpres) q -
      Λ • TestForms.matrix b (normalizedTrialLinearMap b V E Q hQ hpres) (innerₗ V) = 0 := by
  ext i j
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul,
    TestForms.matrix_apply, normalizedTrialLinearMap_apply,
    normalized_reference_pairing b V E Q hQ hpres q Λ hsym heigen hleak,
    normalized_mass_pairing b V E Q hQ hpres hleak, sub_self]

/-- B supplies the kernel trace correction for a signed perturbation form.
The estimate uses the constructed polar map and the complementary form gap. -/
theorem polar_trace_transfer (γ : ℝ) (hγ : 0 < γ) (hΛ : 0 ≤ Λ)
    (hgap : ∀ w : V, (w : H) ∈ Eᗮ → (Λ + γ) * ‖w‖ ^ 2 ≤ q w w)
    (ε : ℝ) (hε : 0 ≤ ε) (hε1 : ε < 1) (hleak : ‖Gram.leakageOperator E Q‖ ≤ ε)
    (a : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hbound : ∀ u v, |a u v| ≤ M * Real.sqrt (q u u) * Real.sqrt (q v v)) :
    |(TestForms.matrix b (normalizedTrialLinearMap b V E Q hQ hpres) a).trace -
      (TestForms.matrix b (trialLinearMap V Q hQ) a).trace| ≤ traceBudget b V Q hQ q Λ γ ε M := by
  simp only [Matrix.trace, Matrix.diag, TestForms.matrix_apply,
    normalizedTrialLinearMap_apply, trialLinearMap_apply]
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ i, |a (normalizedTrial b V E Q hQ hpres (b i))
        (normalizedTrial b V E Q hQ hpres (b i)) -
      a (trial V Q hQ (b i)) (trial V Q hQ (b i))| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ _ := Finset.sum_le_sum (fun i _ =>
      polar_bilinear_transfer b V E Q hQ hpres q Λ hsym heigen γ hγ hΛ hgap
        ε hε hε1 hleak a M hM hbound (b i) (b i))

/-- Upper trace budget for the actual energy-minus-mass deficit. -/
theorem polar_deficit_trace_le (γ : ℝ) (hγ : 0 < γ) (hΛ : 0 ≤ Λ)
    (hgap : ∀ w : V, (w : H) ∈ Eᗮ → (Λ + γ) * ‖w‖ ^ 2 ≤ q w w)
    (ε : ℝ) (hε : 0 ≤ ε) (hε1 : ε < 1) (hleak : ‖Gram.leakageOperator E Q‖ ≤ ε)
    (K G : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hbound : ∀ u v, |(K - Λ • G) u v| ≤ M * Real.sqrt (q u u) * Real.sqrt (q v v)) :
    (TestForms.matrix b (normalizedTrialLinearMap b V E Q hQ hpres) K -
      Λ • TestForms.matrix b (normalizedTrialLinearMap b V E Q hQ hpres) G).trace ≤
    (TestForms.matrix b (trialLinearMap V Q hQ) K -
      Λ • TestForms.matrix b (trialLinearMap V Q hQ) G).trace + traceBudget b V Q hQ q Λ γ ε M := by
  have h := polar_trace_transfer b V E Q hQ hpres q Λ hsym heigen γ hγ hΛ hgap
    ε hε hε1 hleak (K - Λ • G) M hM hbound
  rw [TestForms.matrix_sub_smul, TestForms.matrix_sub_smul] at h
  have hl := le_abs_self ((TestForms.matrix b (normalizedTrialLinearMap b V E Q hQ hpres) K -
    Λ • TestForms.matrix b (normalizedTrialLinearMap b V E Q hQ hpres) G).trace -
    (TestForms.matrix b (trialLinearMap V Q hQ) K - Λ • TestForms.matrix b (trialLinearMap V Q hQ) G).trace)
  linarith

end Bolza.FormTransfer
