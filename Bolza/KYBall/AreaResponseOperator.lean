/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.AreaOperator
import Bolza.KYBall.AreaRankOne
import Bolza.KYBall.FinalAlgebraArea
import Mathlib.Analysis.InnerProductSpace.Rayleigh

noncomputable section

namespace Bolza.KYBall.AreaResponseOperator

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem norm_lower {d z : E} {c : ℝ}
    (h : c * ‖d‖ ^ 2 ≤ inner ℝ z d) : c * ‖d‖ ≤ ‖z‖ := by
  by_cases hd : d = 0
  · simp [hd]
  have hn : 0 < ‖d‖ := norm_pos_iff.mpr hd
  apply (mul_le_mul_iff_left₀ hn).mp
  simpa only [pow_two, mul_assoc] using h.trans (real_inner_le_norm z d)

private theorem projected_norm (P : E →L[ℝ] E)
    (hP : ∀ x y, inner ℝ (P x) y = inner ℝ x (P y))
    (hPP : ∀ f, P (P f) = P f) (f : E) :
    ‖P f‖ ≤ ‖f‖ := by
  have h : (1 : ℝ) * ‖P f‖ ^ 2 ≤ inner ℝ f (P f) := by
    rw [one_mul, ← real_inner_self_eq_norm_sq, hP, hPP]
  simpa only [one_mul] using norm_lower h

private theorem norm_apply_le_of_quadratic (S : E →L[ℝ] E) {a : ℝ} (ha : 0 ≤ a)
    (hs : S.IsSymmetric) (hq : ∀ f, |inner ℝ (S f) f| ≤ a * ‖f‖ ^ 2) (f : E) :
    ‖S f‖ ≤ a * ‖f‖ := by
  have hn : ‖S‖ ≤ a := by
    rw [S.norm_eq_iSup_rayleighQuotient hs]
    apply ciSup_le
    intro x
    by_cases hx : x = 0
    · simpa [hx] using ha
    have hpos : 0 < ‖x‖ ^ 2 := pow_pos (norm_pos_iff.mpr hx) 2
    change |inner ℝ (S x) x / ‖x‖ ^ 2| ≤ a
    rw [abs_div, abs_of_pos hpos]
    exact (div_le_iff₀ hpos).mpr (hq x)
  exact (S.le_opNorm f).trans (mul_le_mul_of_nonneg_right hn (norm_nonneg _))

private theorem projected_quadratic_norm (P S : E →L[ℝ] E) {a : ℝ} (ha : 0 ≤ a)
    (hP : ∀ x y, inner ℝ (P x) y = inner ℝ x (P y))
    (hPP : ∀ f, P (P f) = P f)
    (hs : S.IsSymmetric) (hrs : ∀ f, P (S f) = S f)
    (hq : ∀ f, P f = f → |inner ℝ (S f) f| ≤ a * ‖f‖ ^ 2) (f : E) :
    ‖S f‖ ≤ a * ‖f‖ := by
  apply norm_apply_le_of_quadratic S ha hs _ f
  intro x
  have he : inner ℝ (S x) x = inner ℝ (S (P x)) (P x) := by
    calc
      _ = inner ℝ (S x) (P x) := by rw [← hP, hrs]
      _ = inner ℝ x (S (P x)) := hs x (P x)
      _ = inner ℝ (P x) (S (P x)) := by rw [hP, hrs]
      _ = _ := real_inner_comm _ _
  rw [he]
  exact (hq (P x) (hPP x)).trans
    (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (projected_norm P hP hPP x) 2) ha)

/-- A squared-norm version of the reciprocal interval argument in KY. -/
private theorem reciprocal_norm {α : ℝ} {d z : E} (hα : 0 ≤ α)
    (h : ‖(8.2775 : ℝ) • z - (3 * α) • d‖ ≤ 0.85 * α * ‖d‖) :
    ‖α • d - (3 : ℝ) • z‖ ≤ 0.85 * ‖z‖ := by
  have hsq := pow_le_pow_left₀ (norm_nonneg _) h 2
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [norm_sub_sq_real] at hsq ⊢
  simp only [real_inner_smul_left, real_inner_smul_right, norm_smul,
    Real.norm_eq_abs, mul_pow, sq_abs] at hsq ⊢
  rw [real_inner_comm z d]
  nlinarith only [hsq]

private theorem centered_norm (P T : E →L[ℝ] E) {α c : ℝ} (hα : 0 ≤ α)
    (hP : ∀ x y, inner ℝ (P x) y = inner ℝ x (P y))
    (hPP : ∀ f, P (P f) = P f)
    (hTs : ∀ x y, inner ℝ (T x) y = inner ℝ x (T y))
    (hTr : ∀ f, P (T f) = T f)
    (hTb : ∀ f, P f = f →
      c * ‖f‖ ^ 2 ≤ inner ℝ (T f) f ∧ inner ℝ (T f) f ≤ 1.73 * ‖f‖ ^ 2)
    (hc : α ≤ 3.85 * c) (ha : 2.15 * 1.73 ≤ α) (d : E) (hd : P d = d) :
    ‖α • d - (3 : ℝ) • T d‖ ≤ 0.85 * ‖T d‖ := by
  let S : E →L[ℝ] E := (8.2775 : ℝ) • T - (3 * α) • P
  have hSs : S.IsSymmetric := by
    intro f g
    change inner ℝ (S f) g = inner ℝ f (S g)
    simp only [S, IsSubApply.sub_apply, IsSMulApply.smul_apply,
      inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, hTs, hP]
  have hSr (f : E) : P (S f) = S f := by
    simp only [S, IsSubApply.sub_apply, IsSMulApply.smul_apply,
      map_sub, map_smul, hPP, hTr]
  have hSq (f : E) (hf : P f = f) : |inner ℝ (S f) f| ≤ 0.85 * α * ‖f‖ ^ 2 := by
    have hlow := mul_le_mul_of_nonneg_left (hTb f hf).1 (by norm_num : (0 : ℝ) ≤ 8.2775)
    have hupp := mul_le_mul_of_nonneg_left (hTb f hf).2 (by norm_num : (0 : ℝ) ≤ 8.2775)
    have hcl := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hc (by norm_num : (0 : ℝ) ≤ 2.15)) (sq_nonneg ‖f‖)
    have hau := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left ha (by norm_num : (0 : ℝ) ≤ 3.85)) (sq_nonneg ‖f‖)
    simp only [S, IsSubApply.sub_apply, IsSMulApply.smul_apply,
      inner_sub_left, real_inner_smul_left, hf, real_inner_self_eq_norm_sq]
    exact abs_le.mpr ⟨by nlinarith only [hlow, hcl], by nlinarith only [hupp, hau]⟩
  have hn := projected_quadratic_norm P S (show 0 ≤ 0.85 * α by positivity)
    hP hPP hSs hSr hSq d
  apply reciprocal_norm hα
  simpa only [S, IsSubApply.sub_apply, IsSMulApply.smul_apply, hd] using hn

/-- The abstract projected area equation and its two norm consequences, as in KY. -/
theorem response_bounds (P M : E →L[ℝ] E) (d v w : E) (b c lam : ℝ)
    (hP : ∀ x y, inner ℝ (P x) y = inner ℝ x (P y))
    (hPP : ∀ f, P (P f) = P f)
    (hM : ∀ x y, inner ℝ (M (P x)) (P y) = inner ℝ (P x) (M (P y)))
    (hMb : ∀ f, P f = f →
      c * ‖f‖ ^ 2 ≤ inner ℝ (M f) f ∧ inner ℝ (M f) f ≤ ‖f‖ ^ 2)
    (hd : P d = d) (hv : v = w + M d) (hb : 0 < b)
    (hpair : b * ‖P v‖ ^ 2 ≤ -inner ℝ d (P v))
    (hupper : 1 + 1 / b ≤ 1.73) (hc : 0.974 < c)
    (hlo : 3838882375554 / 1000000000000 ≤ lam) (hhi : lam ≤ 3838887282 / 1000000000) :
    c * ‖d‖ ≤ ‖P w‖ ∧ ‖(c * lam) • d + (3 : ℝ) • P w‖ ≤ 0.85 * ‖P w‖ := by
  let R := AreaRankOne.response d (P v)
  let T := AreaOperator.areaOperator R P M
  have hw : P w = -T d := AreaOperator.projected_response R P M d v w hd hv
    (AreaRankOne.neg_response_eq d (P v) b hb hpair)
  have hTb (f : E) (hf : P f = f) :
      c * ‖f‖ ^ 2 ≤ inner ℝ (T f) f ∧ inner ℝ (T f) f ≤ 1.73 * ‖f‖ ^ 2 := by
    have ho := AreaOperator.areaOperator_bounds R P M b c
      (AreaRankOne.response_bounds d (P v) b hb hpair) hP hMb f hf
    exact ⟨ho.1, ho.2.trans (mul_le_mul_of_nonneg_right hupper (sq_nonneg _))⟩
  constructor
  · rw [hw, norm_neg]
    exact norm_lower (hTb d hd).1
  · by_cases hd0 : d = 0
    · simp [hw, hd0]
    have hcn : 0 < c := by linarith only [hc]
    have hln : 0 ≤ lam := by linarith only [hlo]
    have hcle : c ≤ 173 / 100 := by
      have hn : 0 < ‖d‖ ^ 2 := pow_pos (norm_pos_iff.mpr hd0) 2
      calc
        c ≤ 1.73 := (mul_le_mul_iff_left₀ hn).mp ((hTb d hd).1.trans (hTb d hd).2)
        _ = 173 / 100 := by norm_num
    have hc' : (974 / 1000 : ℝ) < c := by
      have he : (974 / 1000 : ℝ) = 0.974 := by norm_num
      rwa [he]
    have hinterval := FinalAlgebraArea.response_interval hc' hlo hhi
      (le_refl (1 / (173 / 100 : ℝ))) (one_div_le_one_div_of_le hcn hcle)
    have hαlow : 2.15 * 1.73 ≤ c * lam := by
      apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 1.73)).mp
      have hi := hinterval.1
      norm_num at hi ⊢
      linarith only [hi]
    have hαupp : c * lam ≤ 3.85 * c := by
      have hi : lam ≤ (3.85 : ℝ) := by linarith only [hhi]
      simpa only [mul_comm] using mul_le_mul_of_nonneg_left hi hcn.le
    have hTs := AreaOperator.areaOperator_symm R P M (AreaRankOne.response_symm d (P v)) hP hM
    have hTr (f : E) : P (T f) = T f := by
      have hr : P (R f) = R f := by
        change P (AreaRankOne.response d (P v) f) = AreaRankOne.response d (P v) f
        rw [AreaRankOne.response_apply, map_smul, hPP]
      simp only [T, AreaOperator.areaOperator, IsAddApply.add_apply,
        ContinuousLinearMap.comp_apply, map_add, hr, hPP]
    rw [hw, smul_neg, ← sub_eq_add_neg, norm_neg]
    exact centered_norm P T (mul_nonneg hcn.le hln) hP hPP hTs hTr hTb hαupp hαlow d hd

end Bolza.KYBall.AreaResponseOperator
