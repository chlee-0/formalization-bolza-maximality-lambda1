/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartEllipseCorrection

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Bolza.ThinPartEllipseFrontier
open Set Complex MeasureTheory
open ThinPartEllipseDomain (ellipse major minor realBound)
open ThinPartEllipseEndpoint (margin)
local notation "CP" => ℂ × ℂ

/-- Literal exact exponential boundary formula inspected in ellipse_cover. -/
def boundary (a b rho t : ℝ) : ℂ :=
  ((a+b)/2 : ℂ)+((b-a)/2 : ℂ)*
    (((rho : ℂ)*exp ((t : ℂ)*I)+exp ((-(t : ℂ))*I)/(rho : ℂ))/2)

theorem boundary_cartesian (a b rho t : ℝ) (hr : rho≠0) :
    boundary a b rho t=
      (((a+b)/2+major a b rho*Real.cos t : ℝ) : ℂ)+
        ((minor a b rho*Real.sin t : ℝ) : ℂ)*I :=
  ThinPartEllipseDomain.source_boundary_formula a b rho t hr

theorem axes_pos (a b rho : ℝ) (hab : a<b) (hr : 1<rho) :
    0<major a b rho ∧ 0<minor a b rho := by
  have hp : 0<rho := by linarith
  have hi : rho⁻¹<1 := (inv_lt_one₀ hp).mpr hr
  unfold major minor
  constructor
  · exact mul_pos (by linarith) (by positivity)
  · exact mul_pos (by linarith) (by linarith)

/-- Actual real affine homeomorphism from the complex unit disk to the ellipse.
It need not be complex linear or conformal. -/
def affine (a b rho : ℝ) (hA : major a b rho≠0) (hB : minor a b rho≠0) : ℂ ≃ₜ ℂ where
  toFun z := (((a+b)/2+major a b rho*z.re : ℝ) : ℂ)+
    ((minor a b rho*z.im : ℝ) : ℂ)*I
  invFun z := (((z.re-(a+b)/2)/major a b rho : ℝ) : ℂ)+
    ((z.im/minor a b rho : ℝ) : ℂ)*I
  left_inv z := by
    apply Complex.ext <;> simp [hA,hB] <;> field_simp <;> ring
  right_inv z := by
    apply Complex.ext <;> simp [hA,hB] <;> field_simp <;> ring
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

theorem unit_disk (z : ℂ) :
    z∈Metric.closedBall 0 1 ↔ z.re^2+z.im^2≤1 := by
  simp only [Metric.mem_closedBall,dist_zero_right]
  have hh : z.re^2+z.im^2=‖z‖^2 := by
    simpa [Complex.normSq_apply,pow_two] using Complex.normSq_eq_norm_sq z
  rw [hh]
  constructor
  · intro h
    nlinarith [norm_nonneg z]
  · intro h
    nlinarith [norm_nonneg z]

theorem affine_disk (a b rho : ℝ) (hA : major a b rho≠0) (hB : minor a b rho≠0) :
    affine a b rho hA hB '' Metric.closedBall 0 1=ellipse a b rho := by
  ext z
  constructor
  · rintro ⟨w,hw,rfl⟩
    refine ⟨w.re,w.im,(unit_disk w).mp hw,?_,?_⟩ <;> simp [affine]
  · rintro ⟨x,y,hxy,hx,hy⟩
    refine ⟨(x : ℂ)+(y : ℂ)*I,(unit_disk _).mpr (by simpa using hxy),?_⟩
    apply Complex.ext <;> simp [affine,hx,hy]

theorem frontier_affine (a b rho : ℝ) (hA : major a b rho≠0) (hB : minor a b rho≠0) :
    frontier (ellipse a b rho)=affine a b rho hA hB '' Metric.sphere 0 1 := by
  rw [← affine_disk a b rho hA hB,← Homeomorph.image_frontier,
    frontier_closedBall _ one_ne_zero]

theorem affine_exp (a b rho t : ℝ) (hA : major a b rho≠0) (hB : minor a b rho≠0) :
    affine a b rho hA hB (exp ((t : ℂ)*I))=boundary a b rho t := by
  rw [boundary_cartesian a b rho t (by
    intro hz
    apply hA
    simp [major,hz])]
  simp [affine,Complex.exp_mul_I,←Complex.ofReal_cos,←Complex.ofReal_sin]

theorem range_boundary (a b rho : ℝ) (hab : a<b) (hr : 1<rho) :
    range (boundary a b rho)=frontier (ellipse a b rho) := by
  rw [frontier_affine a b rho (axes_pos a b rho hab hr).1.ne'
    (axes_pos a b rho hab hr).2.ne',←Complex.range_exp_mul_I,←range_comp]
  congr 1
  funext t
  exact (affine_exp a b rho t (axes_pos a b rho hab hr).1.ne'
    (axes_pos a b rho hab hr).2.ne').symm

theorem boundary_periodic (a b rho : ℝ) (hr : rho≠0) :
    Function.Periodic (boundary a b rho) (2*Real.pi) := by
  intro t
  simp only [boundary_cartesian a b rho _ hr,Real.cos_add_two_pi,Real.sin_add_two_pi]

/-- One full exact source parameter interval covers the whole actual frontier. -/
theorem boundary_image (a b rho : ℝ) (hab : a<b) (hr : 1<rho) :
    boundary a b rho '' Icc 0 (2*Real.pi)=frontier (ellipse a b rho) := by
  rw [← range_boundary a b rho hab hr]
  simpa using (boundary_periodic a b rho (by linarith)).image_Icc Real.two_pi_pos 0

/-- A bound on the exact source exponential path now supplies the actual frontier
bound required by maximum modulus; no boundary-cover correctness law is supplied. -/
theorem path_bound (F : ℂ → ℂ) (a b rho M : ℝ) (hab : a<b) (hr : 1<rho)
    (hM : ∀ t∈Icc 0 (2*Real.pi),‖F (boundary a b rho t)‖≤M) :
    ∀ z∈frontier (ellipse a b rho),‖F z‖≤M := by
  intro z hz
  rw [← boundary_image a b rho hab hr] at hz
  rcases hz with ⟨t,ht,rfl⟩
  exact hM t ht

theorem path_maximum_bound (F : ℂ → ℂ) (a b rho M : ℝ) (hab : a<b) (hr : 1<rho)
    (hF : AnalyticOnNhd ℂ F (ellipse a b rho))
    (hM : ∀ t∈Icc 0 (2*Real.pi),‖F (boundary a b rho t)‖≤M) :
    ∀ z∈ellipse a b rho,‖F z‖≤M :=
  ThinPartEllipseCorrection.frontier_bound F a b rho M hab hr hF
    (path_bound F a b rho M hab hr hM)

/-- The source endpoint error now uses a bound on its literal exponential path.
All original and changed double integrals have the previously derived integrability. -/
theorem rectangle_path_bound (F : CP → ℂ) (a b c d tau t M : ℝ)
    (hab : a<b) (hcd : c<d) (ht : 1<tau)
    (hF : AnalyticOnNhd ℂ F ((Complex.ofReal '' Icc a b) ×ˢ ellipse c d tau))
    (hM : ∀ x∈Icc a b,∀ theta∈Icc 0 (2*Real.pi),‖F (x,boundary c d tau theta)‖≤M)
    (hdt : |t-d|≤margin c d tau) :
    ‖(∫ x in a..b,∫ y in c..t,F (x,y))-(∫ x in a..b,∫ y in c..d,F (x,y))‖
      ≤|t-d| *(b-a)*M := by
  apply ThinPartEllipseCorrection.rectangle_difference_bound F a b c d tau t M hab hcd ht hF
    _ hdt
  intro x hx
  exact path_bound (fun z => F (x,z)) c d tau M hcd ht (hM x hx)

/-- Actual finite continued weighted Laplacians use the literal source path M.
The safe-domain budget derives holomorphy; the numerical path bound stays explicit. -/
theorem finite_path_bound {ι : Type*} (s : Finset ι) (coef : ι → ℂ)
    (u v : ι → ℕ) (e f : ι → Fin 2) (i j k : Fin 3)
    (a b c d tau t M : ℝ) (hab : a<b) (hcd : c<d) (ht : 1<tau)
    (hangle : realBound c d tau<Real.pi/2)
    (hbudget : (realBound a b 1*(Real.sinh (minor c d tau)*Real.cosh (minor c d tau)/
      (Real.cos (realBound c d tau))^2))^2<1)
    (hM : ∀ x∈Icc a b,∀ theta∈Icc 0 (2*Real.pi),
      ‖ThinPartComplexResidual.flatExtension
        (ThinPartComplexResidual.finiteTrial s coef u v e f i j k)
          (x,boundary c d tau theta)‖≤M)
    (hdt : |t-d|≤margin c d tau) :
    let F := ThinPartComplexResidual.flatExtension
      (ThinPartComplexResidual.finiteTrial s coef u v e f i j k)
    ‖(∫ x in a..b,∫ y in c..t,F (x,y))-(∫ x in a..b,∫ y in c..d,F (x,y))‖
      ≤|t-d| *(b-a)*M := by
  dsimp only
  apply ThinPartEllipseCorrection.finite_difference_bound s coef u v e f i j k
    a b c d tau t M hab hcd ht hangle hbudget _ hdt
  intro x hx
  exact path_bound _ c d tau M hcd ht (hM x hx)

/-- A genuinely nonreal exact source point lies on the actual frontier. The
nonconstant coordinate trial also passes the source-path correction endpoint. -/
theorem source_model :
    boundary 0 1 (5/2) (Real.pi/2)=(1/2 : ℂ)+(21/40 : ℂ)*I ∧
    boundary 0 1 (5/2) (Real.pi/2)∈frontier (ellipse 0 1 (5/2)) ∧
    (boundary 0 1 (5/2) (Real.pi/2)).im≠0 ∧
    ‖(∫ _x in (0 : ℝ)..1,∫ y in (0 : ℝ)..(101/100 : ℝ),(y : ℂ))-
      (∫ _x in (0 : ℝ)..1,∫ y in (0 : ℝ)..1,(y : ℂ))‖≤(7/400 : ℝ) := by
  have hM : ∀ x∈Icc (0 : ℝ) 1,∀ theta∈Icc 0 (2*Real.pi),
      ‖boundary 0 1 (5/2) theta‖≤(7/4 : ℝ) := by
    intro _ _ theta _
    have hz : boundary 0 1 (5/2) theta∈ellipse 0 1 (5/2) :=
      (ThinPartEllipseCorrection.ellipse_closed 0 1 (5/2) (by norm_num)
        (by norm_num)).frontier_subset ((range_boundary 0 1 (5/2) (by norm_num)
          (by norm_num)) ▸ mem_range_self theta)
    obtain ⟨hx,hy⟩ := ThinPartEllipseDomain.ellipse_bounds 0 1 (5/2)
      (by norm_num) (by norm_num) _ hz
    have hh := (Complex.norm_le_abs_re_add_abs_im _).trans (add_le_add hx hy)
    norm_num [realBound,major,minor] at hh
    exact hh
  have he : boundary 0 1 (5/2) (Real.pi/2)=(1/2 : ℂ)+(21/40 : ℂ)*I := by
    rw [boundary_cartesian _ _ _ _ (by norm_num)]
    norm_num [major,minor]
  refine ⟨he,?_,?_,?_⟩
  · rw [←range_boundary 0 1 (5/2) (by norm_num) (by norm_num)]
    exact mem_range_self _
  · rw [he]
    norm_num
  · have h := rectangle_path_bound Prod.snd 0 1 0 1 (5/2) (101/100) (7/4)
      (by norm_num) (by norm_num) (by norm_num) (by intro p hp; exact analyticAt_snd)
      hM (by norm_num [margin,major])
    norm_num at h ⊢
    exact h

end Bolza.ThinPartEllipseFrontier
