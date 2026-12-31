/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartEllipseFrontier
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-! The actual rational Joukowski pullback of an admitted Bernstein ellipse.
This constructs its annular analytic domain; no Laurent coefficient law is supplied. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Bolza.ThinPartVertexJoukowski
open Set Complex
open ThinPartEllipseDomain (ellipse major minor)

def joukowski (z : ℂ) : ℂ := (z+z⁻¹)/2
def map (a b : ℝ) (z : ℂ) : ℂ := ((a+b)/2 : ℂ)+((b-a)/2 : ℂ)*joukowski z
def annulus (rho : ℝ) : Set ℂ := {z | rho⁻¹≤‖z‖ ∧ ‖z‖≤rho}

theorem axes_mono (a b r rho : ℝ) (hab : a≤b) (hr : 1≤r) (hrr : r≤rho) :
    major a b r≤major a b rho ∧ minor a b r≤minor a b rho := by
  have hp : 0<r := by linarith
  have hq : 0<rho := by linarith
  have he : rho+rho⁻¹-(r+r⁻¹)=(rho-r)*(r*rho-1)/(r*rho) := by
    field_simp
    <;> ring
  have hs : r+r⁻¹≤rho+rho⁻¹ := by
    have hn : 0≤(rho-r)*(r*rho-1)/(r*rho) := by
      apply div_nonneg
      · apply mul_nonneg (sub_nonneg.mpr hrr)
        nlinarith
      · positivity
    linarith
  have hi : rho⁻¹≤r⁻¹ := inv_anti₀ hp hrr
  constructor
  · exact mul_le_mul_of_nonneg_left hs (by linarith : 0≤(b-a)/4)
  · exact mul_le_mul_of_nonneg_left (by linarith : r-r⁻¹≤rho-rho⁻¹) (by linarith : 0≤(b-a)/4)

/-- Nesting includes the inner degenerate radius1 ellipse. -/
theorem ellipse_mono (a b r rho : ℝ) (hab : a<b) (hr : 1≤r) (hrr : r≤rho) (hq : 1<rho) :
    ellipse a b r⊆ellipse a b rho := by
  have hpos := ThinPartEllipseFrontier.axes_pos a b rho hab hq
  have hn := ThinPartEllipseDomain.axes_nonneg a b r hab.le hr
  have hm := axes_mono a b r rho hab.le hr hrr
  let A := major a b r/major a b rho
  let B := minor a b r/minor a b rho
  have hA : 0≤A ∧ A≤1 := ⟨div_nonneg hn.1 hpos.1.le,(div_le_one hpos.1).mpr hm.1⟩
  have hB : 0≤B ∧ B≤1 := ⟨div_nonneg hn.2 hpos.2.le,(div_le_one hpos.2).mpr hm.2⟩
  rintro z ⟨x,y,hxy,hx,hy⟩
  refine ⟨A*x,B*y,?_,?_,?_⟩
  · have hA2 : A^2≤1 := by nlinarith
    have hB2 : B^2≤1 := by nlinarith
    nlinarith [mul_nonneg (sub_nonneg.mpr hA2) (sq_nonneg x),
      mul_nonneg (sub_nonneg.mpr hB2) (sq_nonneg y)]
  · rw [hx]
    dsimp [A]
    field_simp [hpos.1.ne']
  · rw [hy]
    dsimp [B]
    field_simp [hpos.2.ne']

theorem map_inv (a b : ℝ) (z : ℂ) : map a b z⁻¹=map a b z := by
  simp only [map,joukowski,inv_inv,add_comm]

/-- The rational circle pullback equals the already checked literal source boundary. -/
theorem map_exp (a b r t : ℝ) (hr : r≠0) :
    map a b ((r : ℂ)*exp ((t : ℂ)*I))=ThinPartEllipseFrontier.boundary a b r t := by
  have he : (exp ((t : ℂ)*I))⁻¹=exp ((-(t : ℂ))*I) := by
    rw [←exp_neg]
    congr 1
    ring
  simp only [map,joukowski,ThinPartEllipseFrontier.boundary,mul_inv_rev,he,div_eq_mul_inv]

theorem boundary_mem (a b r t : ℝ) (hr : r≠0) :
    ThinPartEllipseFrontier.boundary a b r t∈ellipse a b r := by
  rw [ThinPartEllipseFrontier.boundary_cartesian a b r t hr]
  refine ⟨Real.cos t,Real.sin t,?_,?_,?_⟩
  · nlinarith [Real.sin_sq_add_cos_sq t]
  · simp [←Complex.ofReal_cos,←Complex.ofReal_sin]
  · simp [←Complex.ofReal_cos,←Complex.ofReal_sin]

theorem annulus_nonzero (rho : ℝ) (hr : 1<rho) (z : ℂ) (hz : z∈annulus rho) : z≠0 := by
  have hp : 0<rho⁻¹ := inv_pos.mpr (by linarith)
  intro he
  simp only [annulus,mem_ofPred_eq,he,norm_zero] at hz
  linarith [hz.1]

theorem map_mem_outer (a b rho : ℝ) (hab : a<b) (hr : 1<rho) (z : ℂ)
    (hz1 : 1≤‖z‖) (hz2 : ‖z‖≤rho) : map a b z∈ellipse a b rho := by
  have he := map_exp a b ‖z‖ z.arg (by linarith : ‖z‖≠0)
  rw [norm_mul_exp_arg_mul_I] at he
  rw [he]
  exact ellipse_mono a b ‖z‖ rho hab hz1 hz2 hr (boundary_mem a b ‖z‖ z.arg (by linarith))

/-- Both halves of the closed annulus map into the actual filled ellipse. -/
theorem map_mem (a b rho : ℝ) (hab : a<b) (hr : 1<rho) (z : ℂ) (hz : z∈annulus rho) :
    map a b z∈ellipse a b rho := by
  by_cases h : 1≤‖z‖
  · exact map_mem_outer a b rho hab hr z h hz.2
  · have hn : 0<‖z‖ := norm_pos_iff.mpr (annulus_nonzero rho hr z hz)
    have hrp : 0<rho := by linarith
    have hi : 1≤‖z⁻¹‖ := by
      rw [norm_inv]
      exact (one_le_inv₀ hn).mpr (by linarith)
    have hj : ‖z⁻¹‖≤rho := by
      rw [norm_inv]
      exact (inv_le_comm₀ hn hrp).mpr hz.1
    simpa only [map_inv] using map_mem_outer a b rho hab hr z⁻¹ hi hj

theorem map_analytic (a b : ℝ) (z : ℂ) (hz : z≠0) : AnalyticAt ℂ (map a b) z := by
  unfold map joukowski
  fun_prop

theorem pullback_analytic (F : ℂ → ℂ) (a b rho : ℝ) (hab : a<b) (hr : 1<rho)
    (hF : AnalyticOnNhd ℂ F (ellipse a b rho)) :
    AnalyticOnNhd ℂ (fun z => F (map a b z)) (annulus rho) := by
  intro z hz
  exact (hF _ (map_mem a b rho hab hr z hz)).comp
    (map_analytic a b z (annulus_nonzero rho hr z hz))

theorem pullback_bound (F : ℂ → ℂ) (a b rho M : ℝ) (hab : a<b) (hr : 1<rho)
    (hM : ∀ p∈ellipse a b rho,‖F p‖≤M) : ∀ z∈annulus rho,‖F (map a b z)‖≤M := by
  intro z hz
  exact hM _ (map_mem a b rho hab hr z hz)

theorem unit_trace (a b t : ℝ) : map a b (exp ((t : ℂ)*I))=
    (((a+b)/2+(b-a)/2*Real.cos t : ℝ) : ℂ) := by
  have he := map_exp a b 1 t one_ne_zero
  simp only [ofReal_one,one_mul] at he
  rw [he,ThinPartEllipseFrontier.boundary_cartesian a b 1 t one_ne_zero]
  simp only [major,minor,inv_one,sub_self,mul_zero,ofReal_zero,zero_mul,add_zero,
    ofReal_add,ofReal_mul,ofReal_div,ofReal_ofNat,ofReal_one,ofReal_sub,ofReal_cos]
  ring

theorem pullback_inv (F : ℂ → ℂ) (a b : ℝ) (z : ℂ) :
    F (map a b z⁻¹)=F (map a b z) := by rw [map_inv]

theorem trace_even (F : ℂ → ℂ) (a b t : ℝ) :
    F (map a b (exp ((-(t : ℝ) : ℂ)*I)))=F (map a b (exp ((t : ℂ)*I))) := by
  simp only [←ofReal_neg,unit_trace,Real.cos_neg]

theorem trace_periodic (F : ℂ → ℂ) (a b : ℝ) :
    Function.Periodic (fun t : ℝ => F (map a b (exp ((t : ℂ)*I)))) (2*Real.pi) := by
  intro t
  simp only [unit_trace,Real.cos_add_two_pi]

theorem outer_frontier (a b rho : ℝ) (hab : a<b) (hr : 1<rho) (z : ℂ) (hz : ‖z‖=rho) :
    map a b z∈frontier (ellipse a b rho) := by
  have he := map_exp a b ‖z‖ z.arg (by rw [hz];linarith : ‖z‖≠0)
  rw [norm_mul_exp_arg_mul_I,hz] at he
  rw [he,←ThinPartEllipseFrontier.range_boundary a b rho hab hr]
  exact ⟨z.arg,rfl⟩

/-- The actual complex circle trace receives the supplied ellipse frontier bound. -/
theorem outer_bound (F : ℂ → ℂ) (a b rho M : ℝ) (hab : a<b) (hr : 1<rho)
    (hM : ∀ p∈frontier (ellipse a b rho),‖F p‖≤M) :
    ∀ z : ℂ,‖z‖=rho → ‖F (map a b z)‖≤M := by
  intro z hz
  exact hM _ (outer_frontier a b rho hab hr z hz)

/-- The outer imaginary point tests the nonreal minor semiaxis exactly. -/
theorem imaginary_model (a b rho : ℝ) (hr : 1<rho) :
    ((rho : ℂ)*I)∈annulus rho ∧ map a b ((rho : ℂ)*I)=
      (((a+b)/2 : ℝ) : ℂ)+(minor a b rho : ℂ)*I := by
  have hp : 0<rho := by linarith
  have hn : ‖(rho : ℂ)*I‖=rho := by rw [norm_mul,norm_I,mul_one,norm_real,Real.norm_eq_abs,abs_of_pos hp]
  constructor
  · rw [annulus,mem_ofPred_eq,hn]
    exact ⟨(inv_le_one₀ hp).mpr hr.le |>.trans hr.le,le_rfl⟩
  · unfold map joukowski minor
    push_cast
    simp only [mul_inv_rev,inv_I]
    ring

end Bolza.ThinPartVertexJoukowski
