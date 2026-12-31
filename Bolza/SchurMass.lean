/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.MassWeak
public import Bolza.ConformalComparison
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

@[expose] public section
noncomputable section
namespace Bolza.SchurMass
open MeasureTheory
open scoped ENNReal
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Center against the constant element with the actual total mass. -/
def center (M : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (one : V) : V →ₗ[ℝ] V where
  toFun u := u - (M one u / M one one) • one
  map_add' u v := by
    simp only [map_add, add_div, add_smul]
    exact (sub_add_sub_comm u _ v _).symm
  map_smul' r u := by
    simp [map_smul, smul_sub, smul_smul, smul_eq_mul, div_eq_mul_inv, mul_assoc]

/-- Genuine pullback of the mass form under centering. -/
def form (M : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (one : V) : V →ₗ[ℝ] V →ₗ[ℝ] ℝ :=
  M.compl₁₂ (center M one) (center M one)

theorem center_apply (M : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (one u : V) :
    center M one u = u - (M one u / M one one) • one := rfl

theorem form_apply (M : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (one : V)
    (hsym : ∀ u v, M u v = M v u) (hT : M one one ≠ 0) (u v : V) :
    form M one u v = M u v - M one u * M one v / M one one := by
  change M (u - (M one u / M one one) • one) (v - (M one v / M one one) • one) = _
  simp only [map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
  rw [hsym u one]
  field_simp [hT]
  <;> ring

theorem form_symm (M : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (one : V)
    (hsym : ∀ u v, M u v = M v u) (u v : V) : form M one u v = form M one v u :=
  hsym _ _

theorem form_nonneg (M : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (one : V)
    (hM : ∀ u, 0 ≤ M u u) (u : V) : 0 ≤ form M one u u := hM _

theorem centered_orthogonal (M : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (one : V)
    (hT : M one one ≠ 0) (u : V) : M one (center M one u) = 0 := by
  rw [center_apply, map_sub, map_smul]
  simp only [smul_eq_mul]
  field_simp [hT]
  <;> ring

theorem center_one (M : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (one : V) (hT : M one one ≠ 0) :
    center M one one = 0 := by
  rw [center_apply, div_self hT, one_smul, sub_self]

theorem form_one_left (M : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (one : V) (hT : M one one ≠ 0) (u : V) :
    form M one one u = 0 := by
  change M (center M one one) (center M one u) = 0
  rw [center_one M one hT, map_zero, LinearMap.zero_apply]

theorem center_add_constant (M : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (one : V) (hT : M one one ≠ 0) (u : V) (a : ℝ) :
    center M one (u + a • one) = center M one u := by
  rw [map_add, map_smul, center_one M one hT, smul_zero, add_zero]

/-- Quadratic completion gives the minimizing constant, without normalizing
an arbitrary finite area measure into a probability measure. -/
theorem complete_square (M : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (one : V)
    (hsym : ∀ u v, M u v = M v u) (hT : M one one ≠ 0) (u : V) (a : ℝ) :
    M (u - a • one) (u - a • one) =
      form M one u u + M one one * (a - M one u / M one one) ^ 2 := by
  rw [form_apply M one hsym hT]
  simp only [map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
  rw [hsym u one]
  field_simp [hT]
  <;> ring

theorem minimum (M : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (one : V)
    (hsym : ∀ u v, M u v = M v u) (hT : 0 < M one one) (u : V) (a : ℝ) :
    form M one u u ≤ M (u - a • one) (u - a • one) := by
  rw [complete_square M one hsym (ne_of_gt hT)]
  exact le_add_of_nonneg_right (mul_nonneg hT.le (sq_nonneg _))

theorem minimum_attained (M : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (one u : V) :
    form M one u u = M (u - (M one u / M one one) • one) (u - (M one u / M one one) • one) := rfl

theorem form_mono (M N : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (one : V)
    (hsymM : ∀ u v, M u v = M v u) (hT : 0 < M one one)
    (hMN : ∀ v, M v v ≤ N v v) (u : V) : form M one u u ≤ form N one u u := by
  calc
    _ ≤ M (center N one u) (center N one u) := minimum M one hsymM hT u _
    _ ≤ _ := hMN _

/-- Constants have zero Dirichlet pairing, so centering preserves energy. -/
theorem energy_center (K M : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (one : V)
    (hsym : ∀ u v, K u v = K v u) (hconst : ∀ v, K one v = 0) (u : V) :
    K (center M one u) (center M one u) = K u u := by
  rw [center_apply]
  simp only [map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
  rw [hsym u one]
  simp only [hconst, mul_zero, sub_zero]

/-- A conditional variational comparison, not a surface min–max theorem.
The explicit mean-zero energy inequality must still be supplied by geometry. -/
theorem strict_decrease_of_deficit (M N K : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (one : V)
    (hsymM : ∀ u v, M u v = M v u) (hT : 0 < M one one)
    (hMN : ∀ v, M v v ≤ N v v)
    (hsymK : ∀ u v, K u v = K v u) (hconst : ∀ v, K one v = 0)
    (hK : ∀ v, 0 ≤ K v v) (lambda Lambda : ℝ)
    (hvar : ∀ v, N one v = 0 → lambda * N v v ≤ K v v)
    (hLambda : 0 < Lambda) (u : V) (hdef : K u u - Lambda * form M one u u < 0) :
    0 < form M one u u ∧ 0 < form N one u u ∧ lambda < Lambda := by
  have hpos := (UniformDecrease.rayleigh_of_deficit_neg (hK u) hLambda hdef).1
  have hmono := form_mono M N one hsymM hT hMN u
  have hposN : 0 < form N one u u := hpos.trans_le hmono
  have hTN : 0 < N one one := hT.trans_le (hMN one)
  have hv := hvar (center N one u) (centered_orthogonal N one (ne_of_gt hTN) u)
  rw [energy_center K N one hsymK hconst u] at hv
  change lambda * form N one u u ≤ K u u at hv
  have hupper : K u u < Lambda * form N one u u :=
    (show K u u < Lambda * form M one u u by linarith).trans_le
      (mul_le_mul_of_nonneg_left hmono hLambda.le)
  refine ⟨hpos, hposN, ?_⟩
  by_contra hn
  have hle := mul_le_mul_of_nonneg_right (le_of_not_gt hn) hposN.le
  exact (not_le_of_gt (hv.trans_lt hupper)) hle

theorem strict_decrease_of_trace {I : Type*} [Fintype I]
    (M N K : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (one : V)
    (hsymM : ∀ u v, M u v = M v u) (hT : 0 < M one one)
    (hMN : ∀ v, M v v ≤ N v v)
    (hsymK : ∀ u v, K u v = K v u) (hconst : ∀ v, K one v = 0)
    (hK : ∀ v, 0 ≤ K v v) (lambda Lambda : ℝ)
    (hvar : ∀ v, N one v = 0 → lambda * N v v ≤ K v v)
    (hLambda : 0 < Lambda) (trial : I → V)
    (htrace : ∑ i, (K (trial i) (trial i) - Lambda * form M one (trial i) (trial i)) < 0) :
    lambda < Lambda := by
  obtain ⟨i, hi, hratio⟩ := UniformDecrease.trace_witness
    (fun i => K (trial i) (trial i)) (fun i => form M one (trial i) (trial i)) Lambda hLambda
    (fun i => hK (trial i)) htrace
  have hdef : K (trial i) (trial i) - Lambda * form M one (trial i) (trial i) < 0 := by
    have h := (div_lt_iff₀ hi).mp hratio
    linarith
  exact (strict_decrease_of_deficit M N K one hsymM hT hMN hsymK hconst hK lambda Lambda
    hvar hLambda (trial i) hdef).2.2

/-- Convert an uncentered mass lower bound and a first-moment budget to the
centered denominator. Positive total mass is bounded below, not normalized away. -/
theorem lower_of_moments (M : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (one : V)
    (hsym : ∀ u v, M u v = M v u) (T L R : ℝ) (hT : 0 < T) (hMT : T ≤ M one one)
    (u : V) (hdiag : L ≤ M u u) (hmoment : (M one u) ^ 2 ≤ R) :
    L - R / T ≤ form M one u u := by
  have hR : 0 ≤ R := (sq_nonneg _).trans hmoment
  have hM : 0 < M one one := hT.trans_le hMT
  have hdiv : (M one u) ^ 2 / M one one ≤ R / T := by
    apply (div_le_iff₀ hM).mpr
    have heq : R / T * T = R := div_mul_cancel₀ _ (ne_of_gt hT)
    have hmul := mul_le_mul_of_nonneg_left hMT (div_nonneg hR hT.le)
    linarith
  rw [form_apply M one hsym (ne_of_gt hM)]
  rw [pow_two] at hdiv
  linarith

theorem trace_formula {I : Type*} [Fintype I] (M : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (one : V)
    (hsym : ∀ u v, M u v = M v u) (hT : M one one ≠ 0) (trial : I → V) :
    (∑ i, form M one (trial i) (trial i)) =
      (∑ i, M (trial i) (trial i)) - (∑ i, (M one (trial i)) ^ 2) / M one one := by
  simp only [form_apply M one hsym hT, ← pow_two, Finset.sum_sub_distrib, Finset.sum_div]

theorem trace_lower_of_moments {I : Type*} [Fintype I]
    (M : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (one : V) (hsym : ∀ u v, M u v = M v u)
    (T L R : ℝ) (hT : 0 < T) (hMT : T ≤ M one one) (trial : I → V)
    (hdiag : L ≤ ∑ i, M (trial i) (trial i))
    (hmoment : ∑ i, (M one (trial i)) ^ 2 ≤ R) :
    L - R / T ≤ ∑ i, form M one (trial i) (trial i) := by
  have hR : 0 ≤ R := (Finset.sum_nonneg (fun _ _ => sq_nonneg _)).trans hmoment
  have hM : 0 < M one one := hT.trans_le hMT
  have hdiv : (∑ i, (M one (trial i)) ^ 2) / M one one ≤ R / T := by
    apply (div_le_iff₀ hM).mpr
    have heq : R / T * T = R := div_mul_cancel₀ _ (ne_of_gt hT)
    have hmul := mul_le_mul_of_nonneg_left hMT (div_nonneg hR hT.le)
    linarith
  rw [trace_formula M one hsym (ne_of_gt hM) trial]
  linarith

variable {X : Type*} [MeasurableSpace X]
  (vol : Measure X) (e : V →ₗ[ℝ] (X → ℝ)) (he : ∀ u, MemLp (e u) 2 vol)

local notation "M" => MassWeak.mass vol e he

include he in
theorem integral_square (u : V) : Integrable (fun x => (e u x) ^ 2) vol := by
  apply ((he u).integrable_mul (he u)).congr
  filter_upwards [] with x
  simp only [Pi.mul_apply, pow_two]

/-- The Schur complement is the actual integral of the centered square. -/
theorem integral_form (one : V) (heone : ∀ᵐ x ∂vol, e one x = 1) (u : V) :
    form M one u u = ∫ x, (e u x - M one u / M one one) ^ 2 ∂vol := by
  rw [minimum_attained, MassWeak.mass_diag]
  apply integral_congr_ae
  filter_upwards [heone] with x hx
  simp only [map_sub, map_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hx, mul_one]

theorem first_moment (one : V) (heone : ∀ᵐ x ∂vol, e one x = 1) (u : V) :
    M one u = ∫ x, e u x ∂vol := by
  rw [MassWeak.mass_apply]
  apply integral_congr_ae
  filter_upwards [heone] with x hx
  rw [hx, one_mul]

theorem total_mass (one : V) (heone : ∀ᵐ x ∂vol, e one x = 1) :
    M one one = vol.real Set.univ := by
  rw [MassWeak.mass_diag]
  calc
    _ = ∫ _ : X, (1 : ℝ) ∂vol := integral_congr_ae (heone.mono (fun _ hx => by rw [hx]; norm_num))
    _ = _ := by simp

/-- The exact source denominator, with total area retained explicitly. -/
theorem schur_integral (one : V) (heone : ∀ᵐ x ∂vol, e one x = 1)
    (hT : M one one ≠ 0) (u : V) :
    form M one u u = (∫ x, (e u x) ^ 2 ∂vol) - (∫ x, e u x ∂vol) ^ 2 / vol.real Set.univ := by
  rw [form_apply M one (MassWeak.mass_symm vol e he) hT, MassWeak.mass_diag,
    first_moment vol e he one heone u, total_mass vol e he one heone, pow_two]

/-- Measure monotonicity is proved on each actual shifted-square test. -/
theorem integral_mass_mono (area : Measure X) (hea : ∀ u, MemLp (e u) 2 area)
    (hle : vol ≤ area) (u : V) : M u u ≤ MassWeak.mass area e hea u u := by
  rw [MassWeak.mass_diag, MassWeak.mass_diag]
  exact integral_mono_measure hle (Filter.Eventually.of_forall (fun _ => sq_nonneg _))
    (integral_square area e hea u)

theorem measure_mono (area : Measure X) (hea : ∀ u, MemLp (e u) 2 area)
    (hle : vol ≤ area) (one : V) (hT : 0 < M one one) (u : V) :
    form M one u u ≤ form (MassWeak.mass area e hea) one u u :=
  form_mono M _ one (MassWeak.mass_symm vol e he) hT (integral_mass_mono vol e he area hea hle) u

/-- The checked geometric measure minorant can be used directly: L² regularity
on the true area descends to the minorant instead of being assumed twice. -/
theorem measure_mono_of_upper (area : Measure X) (hea : ∀ u, MemLp (e u) 2 area)
    (hle : vol ≤ area) (one : V)
    (hT : 0 < MassWeak.mass vol e (fun u => (hea u).mono_measure hle) one one) (u : V) :
    form (MassWeak.mass vol e (fun u => (hea u).mono_measure hle)) one u u ≤
      form (MassWeak.mass area e hea) one u u :=
  measure_mono vol e (fun u => (hea u).mono_measure hle) area hea hle one hT u

/-- A positive centered mass cannot be an a.e. constant function. -/
theorem nonconstant_of_pos (one : V) (heone : ∀ᵐ x ∂vol, e one x = 1)
    (hT : 0 < M one one) (u : V) (hpos : 0 < form M one u u) :
    ¬ ∃ a : ℝ, ∀ᵐ x ∂vol, e u x = a := by
  rintro ⟨a, ha⟩
  have hmin := minimum M one (MassWeak.mass_symm vol e he) hT u a
  have hz : M (u - a • one) (u - a • one) = 0 := by
    rw [MassWeak.mass_diag]
    apply integral_eq_zero_of_ae
    filter_upwards [ha, heone] with x hx h1
    simp [map_sub, map_smul, hx, h1]
  rw [hz] at hmin
  exact (not_lt_of_ge hmin) hpos

end Bolza.SchurMass
