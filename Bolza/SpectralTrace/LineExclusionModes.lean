/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.SpectralTrace.LineExclusion
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.Indicator

/-! The trivial character in degree three. A constant and one mean-zero invariant eigenfunction give six orthonormal modes of
the representation `1` of degree three, so the cap `RhoCapOrbital.cap_orbital` and the bound `transform_lower` at four are
sufficient. No cap of degree one and no bound for the weight of the constant is necessary.  -/

noncomputable section
set_option autoImplicit false

namespace Bolza.SpectralTrace.LineExclusionModes

open MeasureTheory Set LineExclusion
open scoped BigOperators InnerProductSpace

section Caps

variable (f : ℝ → ℝ) (I : ℝ) (hc : Continuous f) (h0 : ∀ x, 0 ≤ f x)
  (hz : ∀ x, 6 / 5 ≤ |x| → f x = 0) (htotal : (∫ x in Ioi (0 : ℝ), f x) = 1 / 2) (hI : I < 35 / 36)

include hc hz in
private theorem integrable_mul {g : ℝ → ℝ} (hg : Continuous g) : Integrable fun x => f x * g x := by
  refine (hc.mul hg).integrable_of_hasCompactSupport
    (HasCompactSupport.intro' (isCompact_Icc (a := -(6 / 5 : ℝ)) (b := 6 / 5)) isClosed_Icc ?_)
  intro x hx
  have : 6 / 5 ≤ |x| := le_of_not_ge fun h => hx (abs_le.1 h)
  simp [hz x this]

include hc h0 hz htotal hI in
/-- The degree-three cap of the trivial character. -/
theorem trivial_cap_three : I + (∫ x in Ioi (0 : ℝ), f x * lineKernel 1 x) < 1147 / 288 := by
  have h : (∫ x in Ioi (0 : ℝ), f x * lineKernel 1 x) ≤ ∫ x in Ioi (0 : ℝ), f x * (289 / 48) :=
    setIntegral_mono (integrable_mul f hc hz (continuous_lineKernel 1)).integrableOn
      (integrable_mul f hc hz continuous_const).integrableOn
      fun x => mul_le_mul_of_nonneg_left (trivialKernel_le x) (h0 x)
  rw [integral_mul_const, htotal] at h
  linarith

include hc h0 hz htotal hI in
/-- Six modes at or below four do not fit under the cap of degree three. `w` is the family of the transform weights. -/
theorem not_six_low (w : Fin 2 × Fin 3 → ℝ) (hw : ∀ p, (151 / 160 : ℝ) ^ 4 ≤ w p)
    (hcap : ∑ p, w p ≤ I + ∫ x in Ioi (0 : ℝ), f x * lineKernel 1 x) : False := by
  have h1 := trivial_cap_three f I hc h0 hz htotal hI
  have h2 : ∑ _p : Fin 2 × Fin 3, (151 / 160 : ℝ) ^ 4 ≤ ∑ p, w p := Finset.sum_le_sum fun p _ => hw p
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul] at h2
  norm_num at h2
  linarith

include hc h0 hz htotal hI in
/-- The form of degree one with two modes: `transform_lower` at four for both weights. -/
theorem trivial_cap_two :
    1 / 3 * (I + ∫ x in Ioi (0 : ℝ), f x * lineKernel 1 x) < 2 * (151 / 160 : ℝ) ^ 4 := by
  have h := trivial_cap_three f I hc h0 hz htotal hI
  norm_num
  linarith

end Caps

section Modes

variable {X : Type*} [MeasurableSpace X] (μ : Measure X)

/-- A normalized constant and a mean-zero function of norm one. -/
theorem orthonormal_const_mean [IsFiniteMeasure μ] (c : ℂ) (hc : ‖c‖ ^ 2 * μ.real univ = 1)
    (v : Lp ℂ 2 μ) (hv : ‖v‖ = 1) (hmean : ∫ x, v x ∂μ = 0) : Orthonormal ℂ ![Lp.const 2 μ c, v] := by
  have hcoe : ∀ᵐ x ∂μ, (Lp.const 2 μ c : X → ℂ) x = c := Lp.coeFn_const 2 μ c
  have hcc : ⟪Lp.const 2 μ c, Lp.const 2 μ c⟫_ℂ = 1 := by
    rw [L2.inner_def, integral_congr_ae (g := fun _ => ⟪c, c⟫_ℂ)
      (by filter_upwards [hcoe] with x hx; rw [hx]), integral_const,
      inner_self_eq_norm_sq_to_K, Complex.real_smul]
    rw [mul_comm]
    have h := congrArg (fun t : ℝ => (t : ℂ)) hc
    push_cast at h ⊢
    exact h
  have hcv : ⟪Lp.const 2 μ c, v⟫_ℂ = 0 := by
    rw [L2.inner_def, integral_congr_ae (g := fun x => ⟪c, (1 : ℂ)⟫_ℂ * v x)
      (by filter_upwards [hcoe] with x hx; rw [hx]; simp [mul_comm]), integral_const_mul, hmean, mul_zero]
  have hvc : ⟪v, Lp.const 2 μ c⟫_ℂ = 0 := by rw [← inner_conj_symm, hcv, map_zero]
  have hvv : ⟪v, v⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hv]; norm_num
  rw [orthonormal_iff_ite]
  intro i j
  fin_cases i <;> fin_cases j
  · exact hcc
  · exact hcv
  · exact hvc
  · exact hvv

variable {J ι : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq J]

/-- Scalar orthonormal modes in each coordinate. The representatives have the shape of the premise `hvu` of
`RhoModeRows.transform_sum_le`, with `u (j, i) x = Pi.single i (w j x)`. -/
theorem exists_orthonormal_coordinates (w : J → Lp ℂ 2 μ) (hw : Orthonormal ℂ w) :
    ∃ v : J × ι → Lp (EuclideanSpace ℂ ι) 2 μ, Orthonormal ℂ v ∧
      ∀ p, (v p : X → EuclideanSpace ℂ ι) =ᵐ[μ] fun x => WithLp.toLp 2 (Pi.single p.2 (w p.1 x)) := by
  let L (i : ι) : ℂ →L[ℂ] EuclideanSpace ℂ ι := ContinuousLinearMap.toSpanSingleton ℂ (EuclideanSpace.single i 1)
  have hL (i : ι) (a : ℂ) : L i a = WithLp.toLp 2 (Pi.single i a) := by
    ext k
    by_cases hk : k = i
    · subst hk; simp [L]
    · simp [L, hk]
  let v (p : J × ι) : Lp (EuclideanSpace ℂ ι) 2 μ := (L p.2).compLp (w p.1)
  have hv (p : J × ι) : (v p : X → EuclideanSpace ℂ ι) =ᵐ[μ] fun x => L p.2 (w p.1 x) :=
    ContinuousLinearMap.coeFn_compLp (L p.2) (w p.1)
  refine ⟨v, ?_, fun p => (hv p).trans (Filter.Eventually.of_forall fun x => hL _ _)⟩
  rw [orthonormal_iff_ite] at hw ⊢
  rintro ⟨j, i⟩ ⟨k, l⟩
  have hp (a b : ℂ) : ⟪L i a, L l b⟫_ℂ = if i = l then ⟪a, b⟫_ℂ else 0 := by
    have ho := orthonormal_iff_ite.1 (EuclideanSpace.orthonormal_single (𝕜 := ℂ) (ι := ι)) i l
    simp only [L, ContinuousLinearMap.toSpanSingleton_apply, inner_smul_left, inner_smul_right, ho]
    split_ifs <;> simp [mul_comm]
  have hin : ⟪v (j, i), v (k, l)⟫_ℂ = if i = l then ⟪w j, w k⟫_ℂ else 0 := by
    rw [L2.inner_def, integral_congr_ae (g := fun x => if i = l then ⟪w j x, w k x⟫_ℂ else 0)
      (by filter_upwards [hv (j, i), hv (k, l)] with x h1 h2; rw [h1, h2]; exact hp _ _)]
    split_ifs
    · rw [L2.inner_def]
    · simp
  rw [hin, hw]
  by_cases h1 : i = l <;> by_cases h2 : j = k <;> simp [h1, h2]

/-- The six modes of the trivial character. -/
theorem exists_six_modes [IsFiniteMeasure μ] (c : ℂ) (hc : ‖c‖ ^ 2 * μ.real univ = 1)
    (v : Lp ℂ 2 μ) (hv : ‖v‖ = 1) (hmean : ∫ x, v x ∂μ = 0) :
    ∃ V : Fin 2 × Fin 3 → Lp (EuclideanSpace ℂ (Fin 3)) 2 μ, Orthonormal ℂ V ∧
      ∀ p, (V p : X → EuclideanSpace ℂ (Fin 3)) =ᵐ[μ]
        fun x => WithLp.toLp 2 (Pi.single p.2 (![fun _ => c, v] p.1 x)) := by
  obtain ⟨V, hV, h⟩ := exists_orthonormal_coordinates (ι := Fin 3) μ _ (orthonormal_const_mean μ c hc v hv hmean)
  refine ⟨V, hV, ?_⟩
  rintro ⟨j, i⟩
  refine (h (j, i)).trans ?_
  fin_cases j
  · have hcoe : ∀ᵐ x ∂μ, (Lp.const 2 μ c : X → ℂ) x = c := Lp.coeFn_const 2 μ c
    filter_upwards [hcoe] with x hx
    change WithLp.toLp 2 (Pi.single i ((Lp.const 2 μ c : X → ℂ) x)) = WithLp.toLp 2 (Pi.single (M := fun _ => ℂ) i c)
    rw [hx]
  · exact Filter.Eventually.of_forall fun x => rfl

end Modes

end Bolza.SpectralTrace.LineExclusionModes

#print axioms Bolza.SpectralTrace.LineExclusionModes.trivial_cap_three
#print axioms Bolza.SpectralTrace.LineExclusionModes.not_six_low
#print axioms Bolza.SpectralTrace.LineExclusionModes.trivial_cap_two
#print axioms Bolza.SpectralTrace.LineExclusionModes.orthonormal_const_mean
#print axioms Bolza.SpectralTrace.LineExclusionModes.exists_orthonormal_coordinates
#print axioms Bolza.SpectralTrace.LineExclusionModes.exists_six_modes
