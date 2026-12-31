/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartComplexVertex

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Bolza.ThinPartEllipseDomain
open Set Complex
open scoped ContDiff
local notation "CP" => ℂ × ℂ
open ThinPartComplexVertex (safe data project round)

/-- Cartesian semiaxes of the filled Bernstein ellipse over [a,b]. -/
def major (a b rho : ℝ) : ℝ := (b-a)/4*(rho+rho⁻¹)
def minor (a b rho : ℝ) : ℝ := (b-a)/4*(rho-rho⁻¹)
/-- The image of the entire closed real unit disk, not only its boundary. -/
def ellipse (a b rho : ℝ) : Set ℂ :=
  {z | ∃ x y : ℝ,x^2+y^2≤1 ∧ z.re=(a+b)/2+major a b rho*x ∧ z.im=minor a b rho*y}
def realBound (a b rho : ℝ) : ℝ := |(a+b)/2|+major a b rho

theorem axes_nonneg (a b rho : ℝ) (hab : a≤b) (hr : 1≤rho) :
    0≤major a b rho ∧ 0≤minor a b rho := by
  have hp : 0<rho := by linarith
  have hi : rho⁻¹≤1 := (inv_le_one₀ hp).mpr hr
  constructor
  · exact mul_nonneg (by linarith) (add_nonneg hp.le (inv_nonneg.mpr hp.le))
  · exact mul_nonneg (by linarith) (by linarith)

theorem ellipse_bounds (a b rho : ℝ) (hab : a≤b) (hr : 1≤rho)
    (z : ℂ) (hz : z∈ellipse a b rho) :
    |z.re|≤realBound a b rho ∧ |z.im|≤minor a b rho := by
  obtain ⟨x,y,hxy,hx,hy⟩ := hz
  have hx1 : |x|≤1 := (sq_le_one_iff_abs_le_one x).mp (by nlinarith [sq_nonneg y])
  have hy1 : |y|≤1 := (sq_le_one_iff_abs_le_one y).mp (by nlinarith [sq_nonneg x])
  obtain ⟨hA,hB⟩ := axes_nonneg a b rho hab hr
  constructor
  · rw [hx]
    calc
      _ ≤ |(a+b)/2|+|major a b rho*x| := abs_add_le _ _
      _ = |(a+b)/2|+major a b rho*|x| := by rw [abs_mul,abs_of_nonneg hA]
      _ ≤ realBound a b rho := by unfold realBound; nlinarith
  · rw [hy,abs_mul,abs_of_nonneg hB]
    nlinarith

theorem trig_components (z : ℂ) :
    (sin z).re=Real.sin z.re*Real.cosh z.im ∧
    (sin z).im=Real.cos z.re*Real.sinh z.im ∧
    (cos z).re=Real.cos z.re*Real.cosh z.im ∧
    (cos z).im= -Real.sin z.re*Real.sinh z.im := by
  constructor
  · rw [Complex.sin_eq]; simp [←Complex.ofReal_sin,←Complex.ofReal_cos,←Complex.ofReal_sinh,←Complex.ofReal_cosh]
  constructor
  · rw [Complex.sin_eq]; simp [←Complex.ofReal_sin,←Complex.ofReal_cos,←Complex.ofReal_sinh,←Complex.ofReal_cosh]
  constructor
  · rw [Complex.cos_eq]; simp [←Complex.ofReal_sin,←Complex.ofReal_cos,←Complex.ofReal_sinh,←Complex.ofReal_cosh]
  · rw [Complex.cos_eq]; simp [←Complex.ofReal_sin,←Complex.ofReal_cos,←Complex.ofReal_sinh,←Complex.ofReal_cosh]

theorem cosine_normSq (z : ℂ) :
    normSq (cos z)=(Real.cos z.re)^2+(Real.sinh z.im)^2 := by
  obtain ⟨_,_,hc,hi⟩ := trig_components z
  rw [normSq_apply,hc,hi]
  nlinarith [Real.sin_sq_add_cos_sq z.re,Real.cosh_sq_sub_sinh_sq z.im,
    mul_nonneg (sq_nonneg (Real.sin z.re)) (sq_nonneg (Real.sinh z.im))]

theorem tangent_components (z : ℂ) :
    (tan z).re=Real.sin z.re*Real.cos z.re/normSq (cos z) ∧
    (tan z).im=Real.sinh z.im*Real.cosh z.im/normSq (cos z) := by
  obtain ⟨hs,hsi,hc,hci⟩ := trig_components z
  rw [Complex.tan_eq_sin_div_cos]
  constructor
  · rw [div_re,hs,hsi,hc,hci,←add_div]
    congr 1
    linear_combination (Real.sin z.re*Real.cos z.re)*(Real.cosh_sq_sub_sinh_sq z.im)
  · rw [div_im,hs,hsi,hc,hci,←sub_div]
    congr 1
    linear_combination (Real.sinh z.im*Real.cosh z.im)*(Real.sin_sq_add_cos_sq z.re)

/-- Positive quantitative cosine margin throughout the complex strip. -/
theorem strip_cosine (z : ℂ) (A : ℝ) (hA : 0≤A) (hApi : A<Real.pi/2)
    (hx : |z.re|≤A) :
    0<Real.cos A ∧ (Real.cos A)^2≤normSq (cos z) ∧ cos z≠0 := by
  have hc : 0<Real.cos A := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos],hApi⟩
  have hle : Real.cos A≤Real.cos z.re := by
    have h := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg z.re)
      (by linarith [Real.pi_pos] : A≤Real.pi) hx
    simpa only [Real.cos_abs] using h
  have hm : (Real.cos A)^2≤normSq (cos z) := by
    rw [cosine_normSq]
    nlinarith [sq_nonneg (Real.sinh z.im)]
  refine ⟨hc,hm,?_⟩
  intro he
  rw [he] at hm
  norm_num at hm
  nlinarith [sq_pos_of_pos hc]

/-- Explicit tangent bounds. The real-part bound is intentionally coarse; its
imaginary bound tends to zero with the strip height. -/
theorem strip_tangent (z : ℂ) (A B : ℝ) (hA : 0≤A) (hB : 0≤B)
    (hApi : A<Real.pi/2) (hx : |z.re|≤A) (hy : |z.im|≤B) :
    |(tan z).re|≤1/(Real.cos A)^2 ∧
    |(tan z).im|≤Real.sinh B*Real.cosh B/(Real.cos A)^2 := by
  obtain ⟨hc,hd,hn⟩ := strip_cosine z A hA hApi hx
  have hd0 : 0<normSq (cos z) := lt_of_lt_of_le (sq_pos_of_pos hc) hd
  have hs : |Real.sinh z.im|≤Real.sinh B := by
    rw [Real.abs_sinh]; exact Real.sinh_le_sinh.mpr hy
  have hh : Real.cosh z.im≤Real.cosh B := Real.cosh_le_cosh.mpr (by simpa [abs_of_nonneg hB] using hy)
  obtain ⟨hr,hi⟩ := tangent_components z
  constructor
  · rw [hr,abs_div,abs_of_pos hd0,abs_mul]
    calc
      _ ≤ 1/normSq (cos z) := by
        apply div_le_div_of_nonneg_right _ hd0.le
        simpa using mul_le_mul (Real.abs_sin_le_one z.re) (Real.abs_cos_le_one z.re) (abs_nonneg _) (by norm_num : (0 : ℝ)≤1)
      _ ≤ 1/(Real.cos A)^2 := div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos hc) hd
  · rw [hi,abs_div,abs_of_pos hd0,abs_mul,abs_of_pos (Real.cosh_pos _)]
    calc
      _ ≤ (Real.sinh B*Real.cosh B)/normSq (cos z) := by
        apply div_le_div_of_nonneg_right _ hd0.le
        exact mul_le_mul hs hh (Real.cosh_pos _).le (Real.sinh_nonneg_iff.mpr hB)
      _ ≤ (Real.sinh B*Real.cosh B)/(Real.cos A)^2 :=
        div_le_div_of_nonneg_left (mul_nonneg (Real.sinh_nonneg_iff.mpr hB) (Real.cosh_pos _).le) (sq_pos_of_pos hc) hd

/-- A filled product domain criterion containing only component bounds and one
strict real inequality, with all branch laws derived downstream. -/
theorem safe_of_strip (p : CP) (S Y A B : ℝ) (hS : 0≤S) (hY : 0≤Y)
    (hA : 0≤A) (hB : 0≤B) (hApi : A<Real.pi/2)
    (hs : |p.1.re|≤S) (hy : |p.1.im|≤Y)
    (ht : |p.2.re|≤A) (hb : |p.2.im|≤B)
    (hbudget : Y^2+(S*(Real.sinh B*Real.cosh B/(Real.cos A)^2)+Y*(1/(Real.cos A)^2))^2<1) :
    p∈safe := by
  obtain ⟨hr,hi⟩ := strip_tangent p.2 A B hA hB hApi ht hb
  exact ThinPartComplexVertex.safe_of_bounds p Y S _ _ hY hS
    (by positivity) (by positivity) (strip_cosine p.2 A hA hApi ht).2.2 hy hs hi hr hbudget

theorem product_ellipse_safe (a b c d rho tau : ℝ) (hab : a≤b) (hcd : c≤d)
    (hr : 1≤rho) (ht : 1≤tau)
    (hangle : realBound c d tau<Real.pi/2)
    (hbudget : (minor a b rho)^2+
      (realBound a b rho*(Real.sinh (minor c d tau)*Real.cosh (minor c d tau)/(Real.cos (realBound c d tau))^2)+
        minor a b rho*(1/(Real.cos (realBound c d tau))^2))^2<1) :
    ellipse a b rho ×ˢ ellipse c d tau ⊆ safe := by
  intro p hp
  obtain ⟨hs,hy⟩ := ellipse_bounds a b rho hab hr p.1 hp.1
  obtain ⟨hx,hb⟩ := ellipse_bounds c d tau hcd ht p.2 hp.2
  exact safe_of_strip p _ _ _ _ (add_nonneg (abs_nonneg _) (axes_nonneg a b rho hab hr).1)
    (axes_nonneg a b rho hab hr).2 (add_nonneg (abs_nonneg _) (axes_nonneg c d tau hcd ht).1)
    (axes_nonneg c d tau hcd ht).2 hangle hs hy hx hb hbudget

/-- Holomorphy on a neighborhood of the entire filled product ellipse. -/
theorem product_ellipse_holomorphy (a b c d rho tau : ℝ) (hab : a≤b) (hcd : c≤d)
    (hr : 1≤rho) (ht : 1≤tau)
    (hangle : realBound c d tau<Real.pi/2)
    (hbudget : (minor a b rho)^2+
      (realBound a b rho*(Real.sinh (minor c d tau)*Real.cosh (minor c d tau)/(Real.cos (realBound c d tau))^2)+
        minor a b rho*(1/(Real.cos (realBound c d tau))^2))^2<1) :
    AnalyticOnNhd ℂ data (ellipse a b rho ×ˢ ellipse c d tau) ∧
    AnalyticOnNhd ℂ project (ellipse a b rho ×ˢ ellipse c d tau) ∧
    AnalyticOnNhd ℂ round (ellipse a b rho ×ˢ ellipse c d tau) := by
  have h := ThinPartComplexVertex.domain_holomorphy _
    (product_ellipse_safe a b c d rho tau hab hcd hr ht hangle hbudget)
  exact ⟨h.1,h.2.1,h.2.2.1⟩

/-- A genuinely complex filled radius ellipse over the full [0,1] interval, at
angle zero. This tests the filled domain criterion, not just a point or boundary. -/
theorem filled_model :
    ellipse 0 1 2 ×ˢ ellipse 0 0 2 ⊆ safe ∧
    (((1 : ℂ)/2+Complex.I/4,0) : CP)∈ellipse 0 1 2 ×ˢ ellipse 0 0 2 := by
  constructor
  · apply product_ellipse_safe <;> norm_num [realBound,major,minor] <;> linarith [Real.pi_pos]
  · constructor
    · refine ⟨0,2/3,?_,?_,?_⟩ <;> norm_num [major,minor]
    · refine ⟨0,0,?_,?_,?_⟩ <;> norm_num [major,minor]


/-- Agreement with the normalized quadratic definition on nondegenerate axes. -/
theorem ellipse_iff (a b rho : ℝ) (hab : a<b) (hr : 1<rho) (z : ℂ) :
    z∈ellipse a b rho ↔
      ((z.re-(a+b)/2)/major a b rho)^2+(z.im/minor a b rho)^2≤1 := by
  have hp : 0<rho := by linarith
  have hi : rho⁻¹<1 := (inv_lt_one₀ hp).mpr hr
  have hA : 0<major a b rho := mul_pos (by linarith) (by positivity)
  have hB : 0<minor a b rho := mul_pos (by linarith) (by linarith)
  constructor
  · rintro ⟨x,y,hxy,hx,hy⟩
    simpa [hx,hy,hA.ne',hB.ne'] using hxy
  · intro hz
    refine ⟨(z.re-(a+b)/2)/major a b rho,z.im/minor a b rho,hz,?_,?_⟩ <;>
      field_simp [hA.ne',hB.ne'] <;> ring

/-- The usual trigonometric boundary is included in the filled ellipse. -/
theorem ellipse_boundary (a b rho t : ℝ) :
    (((a+b)/2+major a b rho*Real.cos t : ℝ) : ℂ)+
      ((minor a b rho*Real.sin t : ℝ) : ℂ)*I∈ellipse a b rho := by
  refine ⟨Real.cos t,Real.sin t,?_,?_,?_⟩
  · nlinarith [Real.sin_sq_add_cos_sq t]
  · simp [←Complex.ofReal_cos,←Complex.ofReal_sin]
  · simp [←Complex.ofReal_cos,←Complex.ofReal_sin]

/-- The explicit sufficient budget on the full certificate rectangle, using one
common ellipse radius in both independent variables. -/
def northBudget (rho : ℝ) : ℝ := (minor 0 1 rho)^2+
  (realBound 0 1 rho*(Real.sinh (minor 0 (Real.pi/4) rho)*Real.cosh (minor 0 (Real.pi/4) rho)/
    (Real.cos (realBound 0 (Real.pi/4) rho))^2)+
    minor 0 1 rho*(1/(Real.cos (realBound 0 (Real.pi/4) rho))^2))^2

theorem north_limits : realBound 0 (Real.pi/4) 1=Real.pi/4 ∧ northBudget 1=0 := by
  constructor
  · simp [realBound,major]
    rw [abs_of_nonneg (by positivity)]
    ring
  · norm_num [northBudget,minor]

/-- Continuity supplies some strictly enlarged filled ellipse around the entire
real rectangle. No numerical certificate radius is selected by this theorem. -/
theorem exists_north_criteria : ∃ rho : ℝ,1<rho ∧
    realBound 0 (Real.pi/4) rho<Real.pi/2 ∧ northBudget rho<1 := by
  have hm : ContinuousAt (minor 0 1) 1 := by unfold minor; fun_prop (disch := norm_num)
  have hs : ContinuousAt (realBound 0 1) 1 := by unfold realBound major; fun_prop (disch := norm_num)
  have ha : ContinuousAt (realBound 0 (Real.pi/4)) 1 := by
    unfold realBound major; fun_prop (disch := norm_num)
  have hb : ContinuousAt (minor 0 (Real.pi/4)) 1 := by
    unfold minor; fun_prop (disch := norm_num)
  have hc : Real.cos (realBound 0 (Real.pi/4) 1)≠0 := by
    rw [north_limits.1]
    exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos],by linarith [Real.pi_pos]⟩).ne'
  have hd := (Real.continuous_cos.continuousAt.comp ha).pow 2
  have hi := hd.inv₀ (pow_ne_zero 2 hc)
  have hbudget : ContinuousAt northBudget 1 :=
    (hm.pow 2).add (((hs.mul (((Real.continuous_sinh.continuousAt.comp hb).mul (Real.continuous_cosh.continuousAt.comp hb)).mul hi)).add
      (hm.mul (continuousAt_const.mul hi))).pow 2)
  have hnear : ∀ᶠ rho in nhds (1 : ℝ),
      realBound 0 (Real.pi/4) rho<Real.pi/2 ∧ northBudget rho<1 :=
    (ha.eventually (Iio_mem_nhds (by rw [north_limits.1]; linarith [Real.pi_pos]))).and
      (hbudget.eventually (Iio_mem_nhds (by rw [north_limits.2]; norm_num)))
  obtain ⟨eps,heps,hsub⟩ := Metric.mem_nhds_iff.mp hnear
  have hmem : (1+eps/2 : ℝ)∈Metric.ball 1 eps := by
    rw [Metric.mem_ball,Real.dist_eq]
    have he : |1+eps/2-1|=eps/2 := by rw [show 1+eps/2-1=eps/2 by ring,abs_of_pos (by linarith)]
    rw [he]; linarith
  exact ⟨1+eps/2,by linarith,hsub hmem⟩

/-- A uniform filled product ellipse with both radii strictly greater than one
has derived coordinate, projection and round-factor holomorphy. -/
theorem exists_north_product_ellipse : ∃ rho : ℝ,1<rho ∧
    ellipse 0 1 rho ×ˢ ellipse 0 (Real.pi/4) rho ⊆ safe ∧
    AnalyticOnNhd ℂ data (ellipse 0 1 rho ×ˢ ellipse 0 (Real.pi/4) rho) ∧
    AnalyticOnNhd ℂ project (ellipse 0 1 rho ×ˢ ellipse 0 (Real.pi/4) rho) ∧
    AnalyticOnNhd ℂ round (ellipse 0 1 rho ×ˢ ellipse 0 (Real.pi/4) rho) := by
  obtain ⟨rho,hr,ha,hb⟩ := exists_north_criteria
  have hsafe := product_ellipse_safe 0 1 0 (Real.pi/4) rho rho
    (by norm_num) (by positivity) hr.le hr.le ha hb
  have h := product_ellipse_holomorphy 0 1 0 (Real.pi/4) rho rho
    (by norm_num) (by positivity) hr.le hr.le ha hb
  exact ⟨rho,hr,hsafe,h⟩


/-- Exact affine/exponential boundary expression used by the source code. -/
theorem source_boundary_formula (a b rho t : ℝ) (hr : rho≠0) :
    ((a+b)/2 : ℂ)+((b-a)/2 : ℂ)*
      (((rho : ℂ)*exp ((t : ℂ)*I)+exp ((-(t : ℂ))*I)/(rho : ℂ))/2)=
      (((a+b)/2+major a b rho*Real.cos t : ℝ) : ℂ)+
        ((minor a b rho*Real.sin t : ℝ) : ℂ)*I := by
  rw [Complex.exp_mul_I,Complex.exp_mul_I]
  simp only [Complex.cos_neg,Complex.sin_neg]
  unfold major minor
  push_cast
  rw [←Complex.ofReal_cos,←Complex.ofReal_sin]
  push_cast
  field_simp
  ring

/-- The full real interval is contained in every strictly enlarged filled ellipse. -/
theorem real_segment (a b rho x : ℝ) (hab : a<b) (hr : 1<rho) (hx : x∈Icc a b) :
    (x : ℂ)∈ellipse a b rho := by
  have hp : 0<rho := by linarith
  have he : rho*rho⁻¹=1 := mul_inv_cancel₀ hp.ne'
  have hsum : 2≤rho+rho⁻¹ := by nlinarith [sq_nonneg (rho-1)]
  have hA : 0<major a b rho := mul_pos (by linarith) (by positivity)
  have hlen : (b-a)/2≤major a b rho := by unfold major; nlinarith
  apply (ellipse_iff a b rho hab hr (x : ℂ)).mpr
  simp only [ofReal_re,ofReal_im,zero_div,zero_pow (by norm_num : (2 : ℕ)≠0),add_zero]
  apply (sq_le_one_iff_abs_le_one _).mpr
  rw [abs_div,abs_of_pos hA]
  apply (div_le_one hA).mpr
  exact (abs_le.mpr ⟨by linarith [hx.1],by linarith [hx.2]⟩ : |x-(a+b)/2|≤major a b rho)

/-- Finite axial trial values inherit neighborhood holomorphy on every proved
filled ellipse domain; no trial-regularity premise is supplied. -/
theorem finite_values_on {ι : Type*} (s : Finset ι) (coef : ι → ℂ)
    (a b : ι → ℕ) (c d : ι → Fin 2) (i j k : Fin 3)
    (D : Set CP) (hD : D⊆safe) :
    AnalyticOnNhd ℂ (fun q : CP => ∑ l∈s,coef l*
      ((data q).1 k^(2*a l+1)*((data q).1 i^2*(data q).1 j^2)^(b l)*
        (data q).2 k^(c l : ℕ)*((data q).2 i*(data q).2 j)^(d l : ℕ))) D := by
  intro p hp
  exact ThinPartComplexVertex.finite_values_analytic s coef a b c d i j k p (hD hp)


/-- Radius one is exactly the real interval, so mixed ellipse/real integration
sets are covered without requiring a two-complex-variable enlargement. -/
theorem ellipse_one (a b : ℝ) (hab : a<b) :
    ellipse a b 1=Complex.ofReal '' Icc a b := by
  ext z
  constructor
  · rintro ⟨x,y,hxy,hx,hy⟩
    have hx1 := (sq_le_one_iff_abs_le_one x).mp (show x^2≤1 by nlinarith [sq_nonneg y])
    have hxle := abs_le.mp hx1
    refine ⟨z.re,⟨?_,?_⟩,?_⟩
    · simp [major] at hx; nlinarith [mul_nonneg (by linarith : 0≤b-a) (by linarith : 0≤x+1)]
    · simp [major] at hx; nlinarith [mul_nonneg (by linarith : 0≤b-a) (by linarith : 0≤1-x)]
    · apply Complex.ext <;> simp_all [minor]
  · rintro ⟨x,hx,rfl⟩
    have hlen : 0<(b-a)/2 := by linarith
    have hb : |(x-(a+b)/2)/((b-a)/2)|≤1 := by
      rw [abs_div,abs_of_pos hlen]
      apply (div_le_one hlen).mpr
      exact abs_le.mpr ⟨by linarith [hx.1],by linarith [hx.2]⟩
    refine ⟨(x-(a+b)/2)/((b-a)/2),0,?_,?_,?_⟩
    · simpa using (sq_le_one_iff_abs_le_one _).mpr hb
    · simp only [ofReal_re,major,inv_one]
      field_simp; ring
    · simp [minor]

/-- The source's radius ellipse times a real angle interval, with its reduced
explicit sufficient budget. -/
theorem radius_ellipse_real_angles (a b c d rho : ℝ) (hab : a≤b) (hcd : c<d)
    (hr : 1≤rho) (hangle : realBound c d 1<Real.pi/2)
    (hbudget : (minor a b rho)^2+
      (minor a b rho/(Real.cos (realBound c d 1))^2)^2<1) :
    AnalyticOnNhd ℂ data (ellipse a b rho ×ˢ (Complex.ofReal '' Icc c d)) ∧
    AnalyticOnNhd ℂ project (ellipse a b rho ×ˢ (Complex.ofReal '' Icc c d)) ∧
    AnalyticOnNhd ℂ round (ellipse a b rho ×ˢ (Complex.ofReal '' Icc c d)) := by
  rw [←ellipse_one c d hcd]
  apply product_ellipse_holomorphy a b c d rho 1 hab hcd.le hr le_rfl hangle
  simpa [minor,div_eq_mul_inv] using hbudget

/-- The other mixed domain used by the source: real radii times an angle ellipse. -/
theorem real_radii_angle_ellipse (a b c d tau : ℝ) (hab : a<b) (hcd : c≤d)
    (ht : 1≤tau) (hangle : realBound c d tau<Real.pi/2)
    (hbudget : (realBound a b 1*(Real.sinh (minor c d tau)*Real.cosh (minor c d tau)/
      (Real.cos (realBound c d tau))^2))^2<1) :
    AnalyticOnNhd ℂ data ((Complex.ofReal '' Icc a b) ×ˢ ellipse c d tau) ∧
    AnalyticOnNhd ℂ project ((Complex.ofReal '' Icc a b) ×ˢ ellipse c d tau) ∧
    AnalyticOnNhd ℂ round ((Complex.ofReal '' Icc a b) ×ˢ ellipse c d tau) := by
  rw [←ellipse_one a b hab]
  apply product_ellipse_holomorphy a b c d 1 tau hab.le hcd le_rfl ht hangle
  simpa [minor] using hbudget

end Bolza.ThinPartEllipseDomain
