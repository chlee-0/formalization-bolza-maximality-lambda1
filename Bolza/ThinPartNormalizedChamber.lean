/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartChamberSheets

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Bolza.ThinPartNormalizedChamber
open Set Topology Complex
open scoped ContDiff
open ThinPartChamberSheets
local notation "D" => ThinPartChamberTopology.domain

theorem coordinate_bounds (z : ℂ) (hz : z∈D) :
    0<z.re ∧ z.re<1/2 ∧ 0<z.im ∧ z.im<1/2 := by
  have hn := Complex.normSq_nonneg z
  exact ⟨lt_trans hz.1 hz.2.1,by linarith [hz.2.2],hz.1,by linarith [hz.2.1,hz.2.2]⟩

/-- The literal Bolza polynomial stays in a fixed open quadrant on this chamber. -/
theorem polynomial_quadrant (z : ℂ) (hz : z∈D) :
    (z^5-z).re<0 ∧ (z^5-z).im<0 := by
  obtain ⟨hx,hxb,hy,hyb⟩ := coordinate_bounds z hz
  have hx4 : z.re^4<(1/16 : ℝ) := by
    calc z.re^4 < (1/2 : ℝ)^4 := by gcongr
         _ = _ := by norm_num
  have hy4 : z.im^4<(1/16 : ℝ) := by
    calc z.im^4 < (1/2 : ℝ)^4 := by gcongr
         _ = _ := by norm_num
  have hr : (z^5-z).re=z.re*(z.re^4-10*z.re^2*z.im^2+5*z.im^4-1) := by
    simp [pow_succ,Complex.mul_re,Complex.mul_im]
    ring
  have hi : (z^5-z).im=z.im*(5*z.re^4-10*z.re^2*z.im^2+z.im^4-1) := by
    simp [pow_succ,Complex.mul_re,Complex.mul_im]
    ring
  rw [hr,hi]
  constructor
  · apply mul_neg_of_pos_of_neg hx
    nlinarith [mul_nonneg (sq_nonneg z.re) (sq_nonneg z.im)]
  · apply mul_neg_of_pos_of_neg hy
    nlinarith [mul_nonneg (sq_nonneg z.re) (sq_nonneg z.im)]

theorem polynomial_ratio_positive (a z : ℂ) (ha : a∈D) (hz : z∈D) :
    0<((z^5-z)/(a^5-a)).re := by
  obtain ⟨har,hai⟩ := polynomial_quadrant a ha
  obtain ⟨hzr,hzi⟩ := polynomial_quadrant z hz
  have hn : 0<Complex.normSq (a^5-a) := Complex.normSq_pos.mpr (polynomial_nonzero a ha)
  rw [Complex.div_re]
  exact add_pos (div_pos (mul_pos_of_neg_of_neg hzr har) hn)
    (div_pos (mul_pos_of_neg_of_neg hzi hai) hn)

/-- This is literally the normalized exp/log expression in the retained
UnbranchedChart.parametrization, whose joint named import remains deferred. -/
def normalized (b z : ℂ) : ℂ := b*exp (log ((z^5-z)/b^2)/2)

theorem center_nonzero (a b : ℂ) (ha : a∈D) (hb : b^2=a^5-a) : b≠0 := by
  intro he
  have hp := polynomial_nonzero a ha
  apply hp
  rw [←hb,he]
  norm_num

/-- The entire D lies in the existing normalized graph chart's base domain. -/
theorem normalized_slit (a b z : ℂ) (ha : a∈D) (hb : b^2=a^5-a) (hz : z∈D) :
    (z^5-z)/b^2∈slitPlane := by
  rw [hb]
  exact Or.inl (polynomial_ratio_positive a z ha hz)

theorem normalized_square (a b z : ℂ) (ha : a∈D) (hb : b^2=a^5-a) (hz : z∈D) :
    normalized b z^2=z^5-z := by
  rw [normalized,mul_pow,exp_half_square _ (normalized_slit a b z ha hb hz)]
  field_simp [center_nonzero a b ha hb]

theorem normalized_nonzero (a b z : ℂ) (ha : a∈D) (hb : b^2=a^5-a) : normalized b z≠0 :=
  mul_ne_zero (center_nonzero a b ha hb) (exp_ne_zero _)

theorem normalized_center (a b : ℂ) (ha : a∈D) (hb : b^2=a^5-a) : normalized b a=b := by
  simp [normalized,←hb,div_self (pow_ne_zero 2 (center_nonzero a b ha hb))]

theorem normalized_analytic (a b z : ℂ) (ha : a∈D) (hb : b^2=a^5-a) (hz : z∈D) :
    ContDiffAt ℂ ω (normalized b) z := by
  have hr : ContDiff ℂ ω (fun w : ℂ => (w^5-w)/b^2) :=
    ((contDiff_id.pow 5).sub contDiff_id).div_const _
  exact contDiffAt_const.mul (Complex.contDiff_exp.contDiffAt.comp z
    (((Complex.contDiffAt_log (normalized_slit a b z ha hb hz)).comp z hr.contDiffAt).div_const 2))

/-- Continuity prevents either actual nonzero square-root sheet from changing
sign on the connected chamber. The sign is fixed by its actual center value. -/
theorem normalized_agrees (i : Bool) (a z : ℂ) (ha : a∈D) (hz : z∈D) :
    normalized (value i a) z=value i z := by
  let b := value i a
  have hb : b^2=a^5-a := value_square i a ha
  have hrange (w : ℂ) (hw : w∈D) :
      normalized b w/value i w=1 ∨ normalized b w/value i w= -1 := by
    have hs : normalized b w^2=value i w^2 :=
      (normalized_square a b w ha hb hw).trans (value_square i w hw).symm
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with he|he
    · left; rw [he,div_self (value_nonzero i w)]
    · right; rw [he,neg_div,div_self (value_nonzero i w)]
  have hc : ContinuousOn (fun w => (normalized b w/value i w).re) D := by
    intro w hw
    exact (Complex.continuous_re.continuousAt.comp (f := fun w => normalized b w/value i w)
      (((normalized_analytic a b w ha hb hw).continuousAt).div
        ((value_analytic i w hw).continuousAt) (value_nonzero i w))).continuousWithinAt
  have hn (w : ℂ) (hw : w∈D) : (normalized b w/value i w).re≠0 := by
    rcases hrange w hw with he|he <;> rw [he] <;> norm_num
  have hbase : normalized b a/value i a=1 := by
    rw [normalized_center a b ha hb]
    exact div_self (value_nonzero i a)
  have hp := ThinPartChamberTopology.domain_convex.isPreconnected.lt_of_ne hc hn
    (b := (0 : ℝ)) (by exact ⟨a,ha,by rw [hbase]; norm_num⟩) hz
  rcases hrange z hz with he|he
  · have heq := (div_eq_iff (value_nonzero i z)).mp he
    simpa using heq
  · rw [he] at hp
    norm_num at hp

/-- No continuity or root-correctness premise is needed for the literal local
graph selector: it restricts to exactly the already constructed whole sheet. -/
theorem source_identity (i : Bool) (a : ℂ) (ha : a∈D) :
    {p : Affine | p.val.1∈D ∧ p.val.2+normalized (value i a) p.val.1≠0}=source i := by
  ext p
  constructor
  · rintro ⟨hp,hn⟩
    exact ⟨hp,by rwa [normalized_agrees i a _ ha hp] at hn⟩
  · rintro ⟨hp,hn⟩
    exact ⟨hp,by rwa [normalized_agrees i a _ ha hp]⟩

/-- Exact base-target restriction of the retained normalized graph domain. -/
theorem base_domain_restriction (i : Bool) (a : ℂ) (ha : a∈D) :
    D∩{z : ℂ | (z^5-z)/(value i a)^2∈slitPlane}=D := by
  apply Set.inter_eq_left.mpr
  intro z hz
  exact normalized_slit a (value i a) z ha (value_square i a ha) hz

/-- Exact point-domain restriction, including the literal original nonzero selector. -/
theorem graph_source_restriction (i : Bool) (a : ℂ) (ha : a∈D) :
    {p : Affine | p.val.1∈D}∩{p : Affine |
      (p.val.1^5-p.val.1)/(value i a)^2∈slitPlane ∧
        p.val.2+normalized (value i a) p.val.1≠0}=source i := by
  rw [←source_identity i a ha]
  ext p
  constructor
  · rintro ⟨hp,hr,hn⟩
    exact ⟨hp,hn⟩
  · rintro ⟨hp,hn⟩
    exact ⟨hp,normalized_slit a (value i a) _ ha (value_square i a ha) hp,hn⟩

theorem inverse_parameter_identity (i : Bool) (a z : ℂ) (ha : a∈D) (hz : z∈D) :
    ((chart i).symm z).val=(z,(value i a)*exp (log ((z^5-z)/(value i a)^2)/2)) := by
  rw [chart_inverse i z hz,←normalized_agrees i a z ha hz]
  rfl

/-- Both actual sheet selectors at the fixed rational interior center give
existing normalized graph charts whose base domains contain the entire D. -/
theorem interior_normalization (i : Bool) :
    (∀ z∈D,(z^5-z)/(value i (⟨1/4,1/8⟩ : ℂ))^2∈slitPlane) ∧
    (∀ z∈D,normalized (value i (⟨1/4,1/8⟩ : ℂ)) z=value i z) := by
  have ha := ThinPartChamberTopology.interior_model
  exact ⟨fun z hz => normalized_slit _ _ z ha (value_square i _ ha) hz,
    fun z hz => normalized_agrees i _ z ha hz⟩

end Bolza.ThinPartNormalizedChamber
