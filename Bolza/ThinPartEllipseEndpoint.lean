/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartComplexResidual

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Bolza.ThinPartEllipseEndpoint
open Set Complex
open scoped ContDiff
open ThinPartEllipseDomain (ellipse major minor realBound)
local notation "CP" => ℂ × ℂ

/-- Real endpoint overhang of the actual filled ellipse beyond [a,b]. -/
def margin (a b rho : ℝ) : ℝ := major a b rho-(b-a)/2

theorem margin_source_formula (a b rho : ℝ) :
    margin a b rho=(b-a)/2*((rho+rho⁻¹)/2-1) := by
  unfold margin major
  ring

/-- Exact positive-radius factorization; the margin shrinks quadratically at1. -/
theorem margin_factorization (a b rho : ℝ) (hr : rho≠0) :
    margin a b rho=(b-a)*(rho-1)^2/(4*rho) := by
  unfold margin major
  field_simp
  ring

theorem margin_pos (a b rho : ℝ) (hab : a<b) (hr : 1<rho) :
    0<margin a b rho := by
  rw [margin_factorization a b rho (by linarith)]
  exact div_pos (mul_pos (sub_pos.mpr hab) (sq_pos_of_pos (by linarith))) (by linarith)

/-- A real point belongs exactly when it lies between the actual real ellipse
endpoints. The normalized quadratic lemma is used only on nonzero axes. -/
theorem real_mem_iff (a b rho x : ℝ) (hab : a<b) (hr : 1<rho) :
    (x : ℂ)∈ellipse a b rho ↔ |x-(a+b)/2|≤major a b rho := by
  have hp : 0<rho := by linarith
  have hm : 0<major a b rho := mul_pos (by linarith) (by positivity)
  rw [ThinPartEllipseDomain.ellipse_iff a b rho hab hr]
  simp only [ofReal_re,ofReal_im,zero_div,zero_pow (by norm_num : (2 : ℕ)≠0),add_zero]
  rw [sq_le_one_iff_abs_le_one,abs_div,abs_of_pos hm,div_le_one hm]

/-- A symmetric endpoint-distance bound implies actual ellipse admission. -/
theorem endpoint_mem (a b rho t : ℝ) (hab : a<b) (hr : 1<rho)
    (hdt : |t-b|≤margin a b rho) : (t : ℂ)∈ellipse a b rho := by
  apply (real_mem_iff a b rho t hab hr).mpr
  have hb : |b-(a+b)/2|=(b-a)/2 := by
    rw [abs_of_nonneg (by linarith)]
    ring
  calc
    |t-(a+b)/2| = |(t-b)+(b-(a+b)/2)| := by congr 1; ring
    _ ≤ |t-b|+|b-(a+b)/2| := abs_add_le _ _
    _ ≤ margin a b rho+(b-a)/2 := by rw [hb]; linarith [hdt]
    _ = major a b rho := by unfold margin; ring

/-- For an outward upper endpoint, the margin bound is also necessary. -/
theorem outward_endpoint_iff (a b rho t : ℝ) (hab : a<b) (hr : 1<rho) (hbt : b≤t) :
    (t : ℂ)∈ellipse a b rho ↔ t-b≤margin a b rho := by
  rw [real_mem_iff a b rho t hab hr,abs_of_nonneg (by linarith)]
  unfold margin
  constructor <;> intro h <;> linarith

/-- The whole exact endpoint sliver is inside the ellipse, not merely its far
endpoint. This is the geometric premise needed before an interior sup bound. -/
theorem sliver_subset (a b rho t : ℝ) (hab : a<b) (hr : 1<rho)
    (hdt : |t-b|≤margin a b rho) :
    Complex.ofReal '' Icc (min b t) (max b t) ⊆ ellipse a b rho := by
  rintro _ ⟨x,hx,rfl⟩
  apply endpoint_mem a b rho x hab hr
  apply le_trans _ hdt
  by_cases h : b≤t
  · simp only [min_eq_left h,max_eq_right h] at hx
    rw [abs_of_nonneg (by linarith [hx.1] : 0≤x-b),abs_of_nonneg (by linarith : 0≤t-b)]
    linarith [hx.2]
  · have ht : t≤b := le_of_not_ge h
    simp only [min_eq_right ht,max_eq_left ht] at hx
    rw [abs_of_nonpos (by linarith [hx.2] : x-b≤0),abs_of_nonpos (by linarith : t-b≤0)]
    linarith [hx.1]

/-- At the actual default rho=2.5,the available geometric overhang is0.45
of the half-length, so the source's0.1 guard is sufficient there. -/
theorem default_margin (a b : ℝ) : margin a b (5/2)=9/20*((b-a)/2) := by
  norm_num [margin,major]
  ring

theorem default_guard_sliver (a b t : ℝ) (hab : a<b)
    (hdt : |t-b|<((b-a)/2)/10) :
    Complex.ofReal '' Icc (min b t) (max b t) ⊆ ellipse a b (5/2) := by
  apply sliver_subset a b (5/2) t hab (by norm_num)
  rw [default_margin]
  linarith

/-- The source's fixed half-length/10 guard alone is insufficient for arbitrary
rho>1. This is an exact rational counterexample, not a failed numerical campaign. -/
theorem small_radius_guard_counterexample :
    (1 : ℝ)<11/10 ∧ |(101/100 : ℝ)-1|<((1-0)/2)/10 ∧
    (0+1)/2+major 0 1 (11/10)= (441/440 : ℝ) ∧
    ((101/100 : ℝ) : ℂ)∉ellipse 0 1 (11/10) := by
  refine ⟨by norm_num,by norm_num,?_,?_⟩
  · norm_num [major]
  · rw [real_mem_iff 0 1 (11/10) (101/100) (by norm_num) (by norm_num)]
    norm_num [major]

/-- The exact endpoint need not be in the old real interval; its entire sliver
is nevertheless safely admitted by the derived margin and actual angle ellipse. -/
theorem mixed_sliver_safe (a b c d tau t : ℝ) (hab : a<b) (hcd : c<d)
    (ht : 1<tau) (hangle : realBound c d tau<Real.pi/2)
    (hbudget : (realBound a b 1*(Real.sinh (minor c d tau)*Real.cosh (minor c d tau)/
      (Real.cos (realBound c d tau))^2))^2<1)
    (hdt : |t-d|≤margin c d tau) :
    (Complex.ofReal '' Icc a b) ×ˢ (Complex.ofReal '' Icc (min d t) (max d t)) ⊆
      ThinPartComplexVertex.safe := by
  have hD := ThinPartEllipseDomain.product_ellipse_safe a b c d 1 tau hab.le hcd.le
    le_rfl ht.le hangle (by simpa [minor] using hbudget)
  intro p hp
  apply hD
  constructor
  · rw [ThinPartEllipseDomain.ellipse_one a b hab]
    exact hp.1
  · exact sliver_subset c d tau t hcd ht hdt hp.2

/-- The actual finite cleared weighted Laplacian is holomorphic on a
neighborhood of this entire admitted endpoint sliver. No sup norm or interval
execution correctness premise is hidden in this conclusion. -/
theorem finite_sliver_holomorphy {ι : Type*} (s : Finset ι) (coef : ι → ℂ)
    (u v : ι → ℕ) (e f : ι → Fin 2) (i j k : Fin 3)
    (a b c d tau t : ℝ) (hab : a<b) (hcd : c<d) (ht : 1<tau)
    (hangle : realBound c d tau<Real.pi/2)
    (hbudget : (realBound a b 1*(Real.sinh (minor c d tau)*Real.cosh (minor c d tau)/
      (Real.cos (realBound c d tau))^2))^2<1)
    (hdt : |t-d|≤margin c d tau) :
    AnalyticOnNhd ℂ
      (ThinPartComplexResidual.flatExtension (ThinPartComplexResidual.finiteTrial s coef u v e f i j k))
      ((Complex.ofReal '' Icc a b) ×ˢ (Complex.ofReal '' Icc (min d t) (max d t))) :=
  ThinPartComplexResidual.finite_flat_on s coef u v e f i j k _
    (mixed_sliver_safe a b c d tau t hab hcd ht hangle hbudget hdt)

end Bolza.ThinPartEllipseEndpoint
