/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartEllipseEndpoint

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Bolza.ThinPartEllipseCorrection
open Set Complex MeasureTheory
open ThinPartEllipseDomain (ellipse major minor realBound)
open ThinPartEllipseEndpoint (margin)
local notation "CP" => ℂ × ℂ

/-- Closedness uses the actual nondegenerate filled-ellipse equation. -/
theorem ellipse_closed (a b rho : ℝ) (hab : a<b) (hr : 1<rho) :
    IsClosed (ellipse a b rho) := by
  have he : ellipse a b rho = {z : ℂ |
      ((z.re-(a+b)/2)/major a b rho)^2+(z.im/minor a b rho)^2≤1} := by
    ext z
    exact ThinPartEllipseDomain.ellipse_iff a b rho hab hr z
  rw [he]
  exact isClosed_le (by fun_prop) continuous_const

theorem ellipse_bounded (a b rho : ℝ) (hab : a<b) (hr : 1<rho) :
    Bornology.IsBounded (ellipse a b rho) := by
  apply (isBounded_iff_forall_norm_le).mpr
  refine ⟨realBound a b rho+minor a b rho,?_⟩
  intro z hz
  obtain ⟨hx,hy⟩ := ThinPartEllipseDomain.ellipse_bounds a b rho hab.le hr.le z hz
  exact (Complex.norm_le_abs_re_add_abs_im z).trans (add_le_add hx hy)

/-- A bound on the actual frontier controls every point of the filled ellipse. -/
theorem frontier_bound (F : ℂ → ℂ) (a b rho M : ℝ) (hab : a<b) (hr : 1<rho)
    (hF : AnalyticOnNhd ℂ F (ellipse a b rho))
    (hM : ∀ z∈frontier (ellipse a b rho),‖F z‖≤M) :
    ∀ z∈ellipse a b rho,‖F z‖≤M := by
  have hc := ellipse_closed a b rho hab hr
  intro z hz
  exact Complex.norm_le_of_forall_mem_frontier_norm_le (ellipse_bounded a b rho hab hr)
    ⟨hF.differentiableOn,by simpa only [hc.closure_eq] using hF.continuousOn⟩ hM (subset_closure hz)

/-- Admission plus holomorphy gives genuine interval integrability for either
orientation of the endpoint correction. -/
theorem sliver_integrable (F : ℂ → ℂ) (a b rho t : ℝ) (hab : a<b) (hr : 1<rho)
    (hF : AnalyticOnNhd ℂ F (ellipse a b rho)) (hdt : |t-b|≤margin a b rho) :
    IntervalIntegrable (fun x : ℝ => F (x : ℂ)) volume b t := by
  apply ContinuousOn.intervalIntegrable
  apply hF.continuousOn.comp (by fun_prop)
  intro x hx
  exact ThinPartEllipseEndpoint.sliver_subset a b rho t hab hr hdt ⟨x,hx,rfl⟩

theorem sliver_bound (F : ℂ → ℂ) (a b rho t M : ℝ) (hab : a<b) (hr : 1<rho)
    (hF : AnalyticOnNhd ℂ F (ellipse a b rho))
    (hM : ∀ z∈frontier (ellipse a b rho),‖F z‖≤M)
    (hdt : |t-b|≤margin a b rho) :
    ‖∫ x in b..t,F (x : ℂ)‖≤M*|t-b| := by
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro x hx
  apply frontier_bound F a b rho M hab hr hF hM
  exact ThinPartEllipseEndpoint.sliver_subset a b rho t hab hr hdt
    ⟨x,⟨hx.1.le,hx.2⟩,rfl⟩

/-- The correction is exactly the change in upper endpoint, including inward
endpoint changes. Both original and changed integrals are integrable. -/
theorem endpoint_difference (F : ℂ → ℂ) (a b rho t : ℝ) (hab : a<b) (hr : 1<rho)
    (hF : AnalyticOnNhd ℂ F (ellipse a b rho)) (hdt : |t-b|≤margin a b rho) :
    IntervalIntegrable (fun x : ℝ => F (x : ℂ)) volume a b ∧
    IntervalIntegrable (fun x : ℝ => F (x : ℂ)) volume a t ∧
    (∫ x in a..t,F (x : ℂ))-(∫ x in a..b,F (x : ℂ))=
      ∫ x in b..t,F (x : ℂ) := by
  have h₁ : IntervalIntegrable (fun x : ℝ => F (x : ℂ)) volume a b := by
    apply ContinuousOn.intervalIntegrable_of_Icc hab.le
    apply hF.continuousOn.comp (by fun_prop)
    intro x hx
    exact ThinPartEllipseDomain.real_segment a b rho x hab hr hx
  have h₂ := sliver_integrable F a b rho t hab hr hF hdt
  refine ⟨h₁,h₁.trans h₂,?_⟩
  linear_combination -(intervalIntegral.integral_add_adjacent_intervals h₁ h₂)

/-- A continuous rectangular integrand has an integrable iterated sliver.
Clamping to the compact rectangle supplies a global continuous representative. -/
theorem iterated_integrable (G : ℝ × ℝ → ℂ) (a b d t : ℝ) (hab : a≤b)
    (hG : ContinuousOn G (Icc a b ×ˢ uIcc d t)) :
    IntervalIntegrable (fun x => ∫ y in d..t,G (x,y)) volume a b := by
  let H : ℝ → ℝ → ℂ := fun x y => G
    (projIcc a b hab x,projIcc (min d t) (max d t) (min_le_max) y)
  have hH : Continuous H.uncurry := by
    apply hG.comp_continuous (by fun_prop)
    intro p
    exact ⟨(projIcc a b hab p.1).property,
      (projIcc (min d t) (max d t) (min_le_max) p.2).property⟩
  have hi : Continuous (fun x => ∫ y in d..t,H x y) := by
    simp only [intervalIntegral,← integral_Icc_eq_integral_Ioc]
    exact (continuous_parametric_integral_of_continuous hH isCompact_Icc).sub
      (continuous_parametric_integral_of_continuous hH isCompact_Icc)
  apply (hi.intervalIntegrable a b).congr
  intro x hx
  apply intervalIntegral.integral_congr
  intro y hy
  simp only [H,projIcc_of_mem hab ((uIcc_of_le hab) ▸ (uIoc_subset_uIcc hx)),
    projIcc_of_mem min_le_max hy,Subtype.coe_mk]

/-- Literal source error term: actual angle displacement times radius length
 times a uniform bound on the actual angle-ellipse frontier. -/
theorem rectangle_correction (F : CP → ℂ) (a b c d tau t M : ℝ)
    (hab : a<b) (hcd : c<d) (ht : 1<tau)
    (hF : AnalyticOnNhd ℂ F ((Complex.ofReal '' Icc a b) ×ˢ ellipse c d tau))
    (hM : ∀ x∈Icc a b,∀ z∈frontier (ellipse c d tau),‖F (x,z)‖≤M)
    (hdt : |t-d|≤margin c d tau) :
    IntervalIntegrable (fun x : ℝ => ∫ y in d..t,F (x,y)) volume a b ∧
    ‖∫ x in a..b,∫ y in d..t,F (x,y)‖≤|t-d| *(b-a)*M := by
  have hs (x : ℝ) (hx : x∈Icc a b) :
      AnalyticOnNhd ℂ (fun z => F (x,z)) (ellipse c d tau) := by
    intro z hz
    exact (hF (x,z) ⟨⟨x,hx,rfl⟩,hz⟩).comp
      (by fun_prop : AnalyticAt ℂ (fun z : ℂ => ((x : ℂ),z)) z)
  constructor
  · apply iterated_integrable (fun p => F (p.1,p.2)) a b d t hab.le
    apply hF.continuousOn.comp (by fun_prop)
    intro p hp
    exact ⟨⟨p.1,hp.1,rfl⟩,
      ThinPartEllipseEndpoint.sliver_subset c d tau t hcd ht hdt ⟨p.2,hp.2,rfl⟩⟩
  · have hh := intervalIntegral.norm_integral_le_of_norm_le_const
      (a:=a) (b:=b) (C:=M*|t-d|) (f:=fun x : ℝ => ∫ y in d..t,F (x,y))
    have hb : ∀ x∈uIoc a b,‖∫ y in d..t,F ((x : ℂ),(y : ℂ))‖≤M*|t-d| := by
      intro x hx
      have hx' : x∈Icc a b := (uIcc_of_le hab.le) ▸ (uIoc_subset_uIcc hx)
      exact sliver_bound (fun z => F (x,z)) c d tau t M hcd ht (hs x hx') (hM x hx') hdt
    convert hh hb using 1
    rw [abs_of_pos (sub_pos.mpr hab)]
    ring

/-- The original interval and admitted endpoint sliver cover the whole changed
interval, even when the corrected endpoint crosses the lower endpoint. -/
theorem changed_interval_mem (c d tau t x : ℝ) (hcd : c<d) (ht : 1<tau)
    (hdt : |t-d|≤margin c d tau) (hx : x∈uIcc c t) :
    (x : ℂ)∈ellipse c d tau := by
  rcases uIcc_subset_uIcc_union_uIcc (a:=c) (b:=d) (c:=t) hx with hx|hx
  · exact ThinPartEllipseDomain.real_segment c d tau x hcd ht ((uIcc_of_le hcd.le) ▸ hx)
  · exact ThinPartEllipseEndpoint.sliver_subset c d tau t hcd ht hdt ⟨x,hx,rfl⟩

/-- Exact double-integral endpoint difference, with actual integrability of both
rectangles rather than an identity of possibly nonintegrable total integrals. -/
theorem rectangle_endpoint_difference (F : CP → ℂ) (a b c d tau t : ℝ)
    (hab : a<b) (hcd : c<d) (ht : 1<tau)
    (hF : AnalyticOnNhd ℂ F ((Complex.ofReal '' Icc a b) ×ˢ ellipse c d tau))
    (hdt : |t-d|≤margin c d tau) :
    IntervalIntegrable (fun x : ℝ => ∫ y in c..d,F (x,y)) volume a b ∧
    IntervalIntegrable (fun x : ℝ => ∫ y in c..t,F (x,y)) volume a b ∧
    (∫ x in a..b,∫ y in c..t,F (x,y))-(∫ x in a..b,∫ y in c..d,F (x,y))=
      ∫ x in a..b,∫ y in d..t,F (x,y) := by
  have hs (x : ℝ) (hx : x∈Icc a b) :
      AnalyticOnNhd ℂ (fun z => F (x,z)) (ellipse c d tau) := by
    intro z hz
    exact (hF (x,z) ⟨⟨x,hx,rfl⟩,hz⟩).comp
      (by fun_prop : AnalyticAt ℂ (fun z : ℂ => ((x : ℂ),z)) z)
  have hi₁ : IntervalIntegrable (fun x : ℝ => ∫ y in c..d,F (x,y)) volume a b := by
    apply iterated_integrable (fun p => F (p.1,p.2)) a b c d hab.le
    apply hF.continuousOn.comp (by fun_prop)
    intro p hp
    exact ⟨⟨p.1,hp.1,rfl⟩,ThinPartEllipseDomain.real_segment c d tau p.2 hcd ht
      ((uIcc_of_le hcd.le) ▸ hp.2)⟩
  have hi₂ : IntervalIntegrable (fun x : ℝ => ∫ y in c..t,F (x,y)) volume a b := by
    apply iterated_integrable (fun p => F (p.1,p.2)) a b c t hab.le
    apply hF.continuousOn.comp (by fun_prop)
    intro p hp
    exact ⟨⟨p.1,hp.1,rfl⟩,changed_interval_mem c d tau t p.2 hcd ht hdt hp.2⟩
  refine ⟨hi₁,hi₂,?_⟩
  rw [← intervalIntegral.integral_sub hi₂ hi₁]
  apply intervalIntegral.integral_congr
  intro x hx
  exact (endpoint_difference (fun z => F (x,z)) c d tau t hcd ht (hs x
    ((uIcc_of_le hab.le) ▸ hx)) hdt).2.2

theorem rectangle_difference_bound (F : CP → ℂ) (a b c d tau t M : ℝ)
    (hab : a<b) (hcd : c<d) (ht : 1<tau)
    (hF : AnalyticOnNhd ℂ F ((Complex.ofReal '' Icc a b) ×ˢ ellipse c d tau))
    (hM : ∀ x∈Icc a b,∀ z∈frontier (ellipse c d tau),‖F (x,z)‖≤M)
    (hdt : |t-d|≤margin c d tau) :
    ‖(∫ x in a..b,∫ y in c..t,F (x,y))-(∫ x in a..b,∫ y in c..d,F (x,y))‖
      ≤|t-d| *(b-a)*M := by
  rw [(rectangle_endpoint_difference F a b c d tau t hab hcd ht hF hdt).2.2]
  exact (rectangle_correction F a b c d tau t M hab hcd ht hF hM hdt).2

/-- The actual finite continued weighted Laplacian inherits the source correction
estimate under the derived safe-domain budget and an explicit actual frontier bound. -/
theorem finite_difference_bound {ι : Type*} (s : Finset ι) (coef : ι → ℂ)
    (u v : ι → ℕ) (e f : ι → Fin 2) (i j k : Fin 3)
    (a b c d tau t M : ℝ) (hab : a<b) (hcd : c<d) (ht : 1<tau)
    (hangle : realBound c d tau<Real.pi/2)
    (hbudget : (realBound a b 1*(Real.sinh (minor c d tau)*Real.cosh (minor c d tau)/
      (Real.cos (realBound c d tau))^2))^2<1)
    (hM : ∀ x∈Icc a b,∀ z∈frontier (ellipse c d tau),
      ‖ThinPartComplexResidual.flatExtension
        (ThinPartComplexResidual.finiteTrial s coef u v e f i j k) (x,z)‖≤M)
    (hdt : |t-d|≤margin c d tau) :
    let F := ThinPartComplexResidual.flatExtension
      (ThinPartComplexResidual.finiteTrial s coef u v e f i j k)
    ‖(∫ x in a..b,∫ y in c..t,F (x,y))-(∫ x in a..b,∫ y in c..d,F (x,y))‖
      ≤|t-d| *(b-a)*M := by
  dsimp only
  apply rectangle_difference_bound _ a b c d tau t M hab hcd ht _ hM hdt
  apply ThinPartComplexResidual.finite_flat_on
  intro p hp
  apply ThinPartEllipseDomain.product_ellipse_safe a b c d 1 tau hab.le hcd.le
    le_rfl ht.le hangle (by simpa [minor] using hbudget)
  exact ⟨(ThinPartEllipseDomain.ellipse_one a b hab).symm ▸ hp.1,hp.2⟩

/-- A nonconstant coordinate integrand with a genuine nonzero endpoint correction.
The frontier bound and admission hypotheses of the rectangle theorem are discharged. -/
theorem coordinate_model :
    IntervalIntegrable (fun _ : ℝ => ∫ y in (1 : ℝ)..(101/100 : ℝ),(y : ℂ)) volume 0 1 ∧
    ‖∫ _x in (0 : ℝ)..1,∫ y in (1 : ℝ)..(101/100 : ℝ),(y : ℂ)‖=(201/20000 : ℝ) ∧
    (0 : ℝ)<201/20000 ∧
    ‖∫ _x in (0 : ℝ)..1,∫ y in (1 : ℝ)..(101/100 : ℝ),(y : ℂ)‖≤(7/400 : ℝ) := by
  have hM : ∀ x∈Icc (0 : ℝ) 1,∀ z∈frontier (ellipse 0 1 (5/2)),‖z‖≤(7/4 : ℝ) := by
    intro _ _ z hz
    obtain ⟨hx,hy⟩ := ThinPartEllipseDomain.ellipse_bounds 0 1 (5/2)
      (by norm_num) (by norm_num) z ((ellipse_closed 0 1 (5/2) (by norm_num)
        (by norm_num)).frontier_subset hz)
    have hh := (Complex.norm_le_abs_re_add_abs_im z).trans (add_le_add hx hy)
    norm_num [realBound,major,minor] at hh
    exact hh
  have h := rectangle_correction Prod.snd 0 1 0 1 (5/2) (101/100) (7/4)
    (by norm_num) (by norm_num) (by norm_num) (by intro p hp; exact analyticAt_snd) hM
    (by norm_num [margin,major])
  refine ⟨h.1,?_,by norm_num,?_⟩
  · rw [intervalIntegral.integral_ofReal]
    norm_num [integral_id]
  · have hb := h.2
    norm_num at hb ⊢
    exact hb

end Bolza.ThinPartEllipseCorrection
