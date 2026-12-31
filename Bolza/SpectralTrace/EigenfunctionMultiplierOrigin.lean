/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.SpectralTrace.RadialUniquenessEstimate
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section

namespace Bolza.SpectralTrace.EigenfunctionMultiplierOrigin

open Set MeasureTheory

/-- Complex-coefficient version of the regular-origin radial equation. -/
def SolvesOn (a : ℝ → ℂ) (g : ℝ → ℂ) (s : Set ℝ) : Prop :=
  ∀ t ∈ s, deriv (deriv g) t + t⁻¹ • deriv g t = a t • g t

/-- Multiplication by the radius puts the radial equation in divergence form. -/
theorem hasDerivAt_flux {a : ℝ → ℂ} {g : ℝ → ℂ} {s : Set ℝ} {t : ℝ}
    (hode : SolvesOn a g s) (ht : t ∈ s) (ht0 : t ≠ 0)
    (hg' : HasDerivAt (deriv g) (deriv (deriv g) t) t) :
    HasDerivAt (fun x => x • deriv g x) (((t : ℂ) * a t) • g t) t := by
  have h := congrArg (fun v : ℂ => t • v) (hode t ht)
  change t • (deriv (deriv g) t + t⁻¹ • deriv g t) = t • (a t • g t) at h
  rw [smul_add, smul_smul, mul_inv_cancel₀ ht0, one_smul] at h
  have hright : t • (a t • g t) = ((t : ℂ) * a t) • g t := by
    simp only [Complex.real_smul, smul_eq_mul, mul_assoc]
  rw [← hright, ← h]
  simpa only [id_eq, one_smul] using (hasDerivAt_id t).fun_smul hg'

/-- Integrate the derivative of `t • deriv g t` from the regular origin.
The flux at zero vanishes by continuity of `deriv g` and the factor `t`. -/
theorem flux_eq_integral {U : Set ℝ} {R r : ℝ} {a : ℝ → ℂ} {g : ℝ → ℂ}
    (hU : IsOpen U) (hRU : Icc 0 R ⊆ U) (hg : ContDiffOn ℝ 2 g U)
    (ha : ContinuousOn a (Icc 0 R)) (hode : SolvesOn a g (Ioo 0 R))
    (hr : r ∈ Icc 0 R) :
    r • deriv g r = ∫ t in 0..r, ((t : ℂ) * a t) • g t := by
  have hsub : Icc 0 r ⊆ Icc 0 R := fun _ ht => ⟨ht.1, ht.2.trans hr.2⟩
  have hg' : ContDiffOn ℝ 1 (deriv g) U :=
    hg.deriv_of_isOpen hU (by simp only [one_add_one_eq_two, le_refl])
  have hcont : ContinuousOn (fun t => t • deriv g t) (Icc 0 r) :=
    continuousOn_id.smul (hg'.continuousOn.mono (hsub.trans hRU))
  have hint : ContinuousOn (fun t : ℝ => ((t : ℂ) * a t) • g t) (Icc 0 r) :=
    (Complex.continuous_ofReal.continuousOn.mul (ha.mono hsub)).smul (hg.continuousOn.mono (hsub.trans hRU))
  have hd (t : ℝ) (ht : t ∈ Ioo 0 r) :
      HasDerivAt (fun x => x • deriv g x) (((t : ℂ) * a t) • g t) t := by
    have htU : t ∈ U := hRU ⟨ht.1.le, ht.2.le.trans hr.2⟩
    exact hasDerivAt_flux hode ⟨ht.1, ht.2.trans_le hr.2⟩ ht.1.ne'
      (((hg'.differentiableOn_one t htU).differentiableAt (hU.mem_nhds htU)).hasDerivAt)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr.1 hcont hd
    (hint.intervalIntegrable_of_Icc hr.1)
  simpa only [zero_smul, sub_zero] using h.symm

private theorem norm_integral_le_linear {f : ℝ → ℂ} {r C : ℝ} (hr : 0 ≤ r)
    (hf : ContinuousOn f (Icc 0 r)) (hbound : ∀ t ∈ Icc 0 r, ‖f t‖ ≤ C * t) :
    ‖∫ t in 0..r, f t‖ ≤ C * r ^ 2 / 2 := by
  have hlin : Continuous (fun t : ℝ => C * t) := continuous_const.mul continuous_id
  calc
    ‖∫ t in 0..r, f t‖ ≤ ∫ t in 0..r, ‖f t‖ :=
      intervalIntegral.norm_integral_le_integral_norm hr
    _ ≤ ∫ t in 0..r, C * t := intervalIntegral.integral_mono_on hr
      (hf.norm.intervalIntegrable_of_Icc hr) (hlin.intervalIntegrable 0 r) hbound
    _ = C * r ^ 2 / 2 := by
      rw [intervalIntegral.integral_const_mul, integral_id]
      ring

/-- The integrated equation gives the bound `M * r * B / 2` for `‖g'(r)‖`.
Here `M` bounds the coefficient and `B` bounds `‖g‖` on `[0,r]`. -/
theorem norm_deriv_le_of_flux_eq_integral {g : ℝ → ℂ} {a : ℝ → ℂ} {r M B : ℝ}
    (hr : 0 ≤ r) (hg : ContinuousOn g (Icc 0 r)) (ha : ContinuousOn a (Icc 0 r))
    (hg₀' : deriv g 0 = 0) (hM : ∀ t ∈ Icc 0 r, ‖a t‖ ≤ M)
    (hB : ∀ t ∈ Icc 0 r, ‖g t‖ ≤ B)
    (hflux : r • deriv g r = ∫ t in 0..r, ((t : ℂ) * a t) • g t) :
    ‖deriv g r‖ ≤ M * r * B / 2 := by
  rcases eq_or_lt_of_le hr with hzero | hpos
  · subst r
    simp [hg₀']
  have hf : ContinuousOn (fun t : ℝ => ((t : ℂ) * a t) • g t) (Icc 0 r) :=
    (Complex.continuous_ofReal.continuousOn.mul ha).smul hg
  have hb (t : ℝ) (ht : t ∈ Icc 0 r) : ‖((t : ℂ) * a t) • g t‖ ≤ (M * B) * t := by
    rw [norm_smul, norm_mul, Complex.norm_real, Real.norm_eq_abs t, abs_of_nonneg ht.1, mul_assoc]
    calc
      t * (‖a t‖ * ‖g t‖) ≤ t * (M * B) := mul_le_mul_of_nonneg_left
        (mul_le_mul (hM t ht) (hB t ht) (norm_nonneg _) ((norm_nonneg _).trans (hM t ht))) ht.1
      _ = (M * B) * t := mul_comm _ _
  have hi := norm_integral_le_linear hr hf hb
  rw [← hflux, norm_smul, Real.norm_eq_abs r, abs_of_nonneg hr] at hi
  refine le_of_mul_le_mul_left ?_ hpos
  exact hi.trans_eq (by ring)

open RadialUniquenessEstimate (norm_le_of_norm_deriv_le)

/-- The maximum norm of `g` on `[0,R]` vanishes if `M * R² / 4 < 1`,
where `M` bounds the coefficient. -/
theorem eq_zero_on_of_small {U : Set ℝ} {R M : ℝ} {a : ℝ → ℂ} {g : ℝ → ℂ}
    (hU : IsOpen U) (hRU : Icc 0 R ⊆ U) (hR : 0 ≤ R) (hg : ContDiffOn ℝ 2 g U)
    (ha : ContinuousOn a (Icc 0 R)) (hode : SolvesOn a g (Ioo 0 R))
    (h₀ : g 0 = 0) (h₀' : deriv g 0 = 0)
    (hM : ∀ t ∈ Icc 0 R, ‖a t‖ ≤ M) (hsmall : M * R ^ 2 / 4 < 1) :
    EqOn g (fun _ => 0) (Icc 0 R) := by
  have hgC : ContinuousOn g (Icc 0 R) := hg.continuousOn.mono hRU
  have hg'C : ContinuousOn (deriv g) (Icc 0 R) :=
    (hg.continuousOn_deriv_of_isOpen hU (by norm_num)).mono hRU
  obtain ⟨x, hx, hxmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0, le_rfl, hR⟩ hgC.norm
  have hB : ∀ t ∈ Icc 0 R, ‖g t‖ ≤ ‖g x‖ := isMaxOn_iff.mp hxmax
  have hderiv (t : ℝ) (ht : t ∈ Icc 0 R) : ‖deriv g t‖ ≤ M * t * ‖g x‖ / 2 := by
    have hsub : Icc 0 t ⊆ Icc 0 R := fun _ hs => ⟨hs.1, hs.2.trans ht.2⟩
    exact norm_deriv_le_of_flux_eq_integral ht.1 (hgC.mono hsub) (ha.mono hsub) h₀'
      (fun s hs => hM s (hsub hs)) (fun s hs => hB s (hsub hs))
      (flux_eq_integral hU hRU hg ha hode ht)
  have hxsub : Icc 0 x ⊆ Icc 0 R := fun _ ht => ⟨ht.1, ht.2.trans hx.2⟩
  have hxderiv (t : ℝ) (ht : t ∈ Ioo 0 x) : HasDerivAt g (deriv g t) t := by
    have htU : t ∈ U := hRU (hxsub (Ioo_subset_Icc_self ht))
    exact ((hg.differentiableOn two_ne_zero t htU).differentiableAt (hU.mem_nhds htU)).hasDerivAt
  have hvalue := norm_le_of_norm_deriv_le hx.1 (hgC.mono hxsub) (hg'C.mono hxsub) hxderiv h₀
    (fun t ht => hderiv t (hxsub ht))
  have hM₀ : 0 ≤ M := (norm_nonneg (a x)).trans (hM x hx)
  have hfactor : M * x ^ 2 / 4 ≤ M * R ^ 2 / 4 := by
    have hs := mul_le_mul_of_nonneg_left ((sq_le_sq₀ hx.1 hR).mpr hx.2) hM₀
    linarith only [hs]
  have hmaxzero : ‖g x‖ = 0 := by
    by_contra hne
    have hpos : 0 < ‖g x‖ := lt_of_le_of_ne (norm_nonneg _) (fun he => hne he.symm)
    have hlt := mul_lt_mul_of_pos_right hsmall hpos
    rw [one_mul] at hlt
    exact (not_lt_of_ge (hvalue.trans (mul_le_mul_of_nonneg_right hfactor hpos.le))) hlt
  intro t ht
  exact norm_eq_zero.mp (le_antisymm ((hB t ht).trans_eq hmaxzero) (norm_nonneg _))

private theorem exists_small_radius {a : ℝ → ℂ} {R : ℝ} (hR : 0 < R)
    (ha : ContinuousOn a (Icc 0 R)) :
    ∃ δ M : ℝ, 0 < δ ∧ δ ≤ R ∧ (∀ t ∈ Icc 0 δ, ‖a t‖ ≤ M) ∧ M * δ ^ 2 / 4 < 1 := by
  obtain ⟨x, _, hxmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0, le_rfl, hR.le⟩ ha.norm
  let M := ‖a x‖
  have hM : 0 ≤ M := norm_nonneg _
  let δ := min R (1 / (M + 1))
  have hδ : 0 < δ := lt_min hR (div_pos zero_lt_one (by linarith))
  have hδR : δ ≤ R := min_le_left _ _
  have hδM : δ * (M + 1) ≤ 1 :=
    (le_div_iff₀ (by linarith : 0 < M + 1)).mp (min_le_right _ _)
  have hδ₁ : δ ≤ 1 := (le_mul_of_one_le_right hδ.le (by linarith : 1 ≤ M + 1)).trans hδM
  have hδ₂ : δ ^ 2 ≤ δ := by
    simpa only [pow_two, mul_one] using mul_le_mul_of_nonneg_left hδ₁ hδ.le
  refine ⟨δ, M, hδ, hδR, fun t ht => isMaxOn_iff.mp hxmax t ⟨ht.1, ht.2.trans hδR⟩, ?_⟩
  nlinarith only [mul_le_mul_of_nonneg_left hδ₂ hM, hδM, hδ.le]

/-- Regular-origin uniqueness on a sufficiently small closed interval. -/
theorem exists_eq_zero_on_near_origin {U : Set ℝ} {R : ℝ} {a : ℝ → ℂ} {g : ℝ → ℂ}
    (hU : IsOpen U) (hRU : Icc 0 R ⊆ U) (hR : 0 < R) (hg : ContDiffOn ℝ 2 g U)
    (ha : ContinuousOn a (Icc 0 R)) (hode : SolvesOn a g (Ioo 0 R))
    (h₀ : g 0 = 0) (h₀' : deriv g 0 = 0) :
    ∃ δ ∈ Ioc 0 R, EqOn g (fun _ => 0) (Icc 0 δ) := by
  obtain ⟨δ, M, hδ, hδR, hM, hsmall⟩ := exists_small_radius hR ha
  have hsub : Icc 0 δ ⊆ Icc 0 R := fun _ ht => ⟨ht.1, ht.2.trans hδR⟩
  exact ⟨δ, ⟨hδ, hδR⟩, eq_zero_on_of_small hU (hsub.trans hRU) hδ.le hg (ha.mono hsub)
    (fun t ht => hode t ⟨ht.1, ht.2.trans_le hδR⟩) h₀ h₀' hM hsmall⟩

end Bolza.SpectralTrace.EigenfunctionMultiplierOrigin
