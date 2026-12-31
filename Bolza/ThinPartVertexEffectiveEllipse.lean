/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartVertexComplexDisk

/-! An explicit filled complex product ellipse for the actual vertex density.
The source partners remain independent throughout. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
namespace Bolza.ThinPartVertexEffectiveEllipse
open Set Complex
local notation "CP" => ℂ × ℂ
open ThinPartComplexVertex (height safe)
open ThinPartVertexDensityFactor (z zs)

/-- The retained principal exp-log root has nonnegative real part, even at zero. -/
theorem root_re_nonneg (w : ℂ) : 0≤(ThinPartComplexVertex.root w).re := by
  have ha : (log w/2).im∈Icc (-(Real.pi/2)) (Real.pi/2) := by
    simp only [div_ofNat_im,log_im]
    constructor <;> linarith [neg_pi_lt_arg w,arg_le_pi w]
  rw [ThinPartComplexVertex.root,exp_re]
  exact mul_nonneg (Real.exp_pos _).le (Real.cos_nonneg_of_mem_Icc ha)

theorem height_denominator (p : CP) : 1≤‖height p+1‖ := by
  have hr := root_re_nonneg (ThinPartComplexVertex.radicand p)
  have hb := Complex.re_le_norm (height p+1)
  simp only [add_re,one_re] at hb
  change 0≤(height p).re at hr
  linarith

/-- Direct Cartesian estimate; no phase or real conjugacy premise is needed. -/
theorem partner_norm_bounds (p : CP) :
    ‖z p‖≤‖p.1‖*(1+‖tan p.2‖) ∧ ‖zs p‖≤‖p.1‖*(1+‖tan p.2‖) := by
  have hn := height_denominator p
  have hdiv : ‖p.1/(height p+1)‖≤‖p.1‖ := by
    rw [norm_div]
    exact (div_le_iff₀ (by linarith : 0<‖height p+1‖)).2
      (by nlinarith [norm_nonneg p.1])
  have hprod : ‖I*(p.1*tan p.2/(height p+1))‖≤‖p.1‖*‖tan p.2‖ := by
    rw [norm_mul,norm_I,one_mul,norm_div,norm_mul]
    apply (div_le_iff₀ (by linarith : 0<‖height p+1‖)).2
    exact le_mul_of_one_le_right (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hn
  constructor
  · exact (norm_add_le _ _).trans (by change ‖p.1/(height p+1)‖+‖I*(p.1*tan p.2/(height p+1))‖≤_;nlinarith)
  · exact (norm_sub_le _ _).trans (by change ‖p.1/(height p+1)‖+‖I*(p.1*tan p.2/(height p+1))‖≤_;nlinarith)

theorem norm_admission (p : CP) (hc : cos p.2≠0) (hs : ‖p.1‖≤1/250)
    (ht : ‖tan p.2‖≤20) : p∈safe ∧ ‖z p‖≤1/10 ∧ ‖zs p‖≤1/10 := by
  have hp : ‖p.1*tan p.2‖≤(2/25:ℝ) := by
    rw [norm_mul]
    nlinarith [mul_le_mul hs ht (norm_nonneg _) (by norm_num : (0:ℝ)≤1/250)]
  have hi := Complex.abs_im_le_norm p.1
  have hj := Complex.abs_im_le_norm (p.1*tan p.2)
  have hb : p.1.im^2+(p.1*tan p.2).im^2<1 := by
    have h1 : |p.1.im|≤1/250 := hi.trans hs
    have h2 : |(p.1*tan p.2).im|≤2/25 := hj.trans hp
    nlinarith [sq_nonneg p.1.im,sq_nonneg (p.1*tan p.2).im,
      (abs_le.mp h1).1,(abs_le.mp h1).2,(abs_le.mp h2).1,(abs_le.mp h2).2]
  have ht1 : 1+‖tan p.2‖≤(21:ℝ) := by linarith
  have hmul := mul_le_mul hs ht1
    (by positivity : (0:ℝ)≤1+‖tan p.2‖) (by norm_num : (0:ℝ)≤1/250)
  exact ⟨⟨hc,hb⟩,by nlinarith [(partner_norm_bounds p).1],by nlinarith [(partner_norm_bounds p).2]⟩

/-- Coarse exact hyperbolic bounds reused from the checked collar inequalities. -/
theorem hyperbolic_bounds : Real.sinh (1/10)<2 ∧ Real.cosh (1/10)<2 := by
  have hs := Real.sinh_le_sinh.mpr (by norm_num [ThinPartCollar.width] : (1/10:ℝ)≤ThinPartCollar.width)
  have hc := Real.cosh_le_cosh.mpr (by norm_num [ThinPartCollar.width] : |(1/10:ℝ)|≤|ThinPartCollar.width|)
  exact ⟨by linarith [ThinPartCollar.sinh_width_bound],by linarith [ThinPartCollar.cosh_width_bound]⟩

theorem angle_strip (theta : ℂ) (hr : |theta.re|≤Real.pi/3) (hi : |theta.im|≤1/10) :
    cos theta≠0 ∧ ‖tan theta‖≤20 := by
  have hc := ThinPartEllipseDomain.strip_cosine theta (Real.pi/3)
    (by positivity) (by linarith [Real.pi_pos]) hr
  have ht := ThinPartEllipseDomain.strip_tangent theta (Real.pi/3) (1/10)
    (by positivity) (by norm_num) (by linarith [Real.pi_pos]) hr hi
  rw [Real.cos_pi_div_three] at ht
  norm_num at ht
  have hm : Real.sinh (1/10)*Real.cosh (1/10)≤4 := by
    nlinarith [hyperbolic_bounds.1,hyperbolic_bounds.2,Real.sinh_nonneg_iff.mpr (by norm_num : (0:ℝ)≤1/10),Real.cosh_pos (1/10)]
  exact ⟨hc.2.2,by linarith [Complex.norm_le_abs_re_add_abs_im (tan theta)]⟩

/-- The concrete domain uses different explicit radial and angular Bernstein radii. -/
def productDomain : Set CP :=
  ThinPartEllipseDomain.ellipse (-(1/1000:ℝ)) (1/1000) 2 ×ˢ
    ThinPartEllipseDomain.ellipse 0 (Real.pi/4) (11/10)

theorem radial_ellipse_bound (s : ℂ)
    (hs : s∈ThinPartEllipseDomain.ellipse (-(1/1000:ℝ)) (1/1000) 2) : ‖s‖≤1/250 := by
  have h := ThinPartEllipseDomain.ellipse_bounds (-(1/1000:ℝ)) (1/1000) 2
    (by norm_num) (by norm_num) s hs
  norm_num [ThinPartEllipseDomain.realBound,ThinPartEllipseDomain.major,ThinPartEllipseDomain.minor] at h
  linarith [Complex.norm_le_abs_re_add_abs_im s]

theorem angular_ellipse_bounds (theta : ℂ)
    (ht : theta∈ThinPartEllipseDomain.ellipse 0 (Real.pi/4) (11/10)) :
    |theta.re|≤Real.pi/3 ∧ |theta.im|≤1/10 := by
  have h := ThinPartEllipseDomain.ellipse_bounds 0 (Real.pi/4) (11/10)
    (by positivity) (by norm_num) theta ht
  norm_num [ThinPartEllipseDomain.realBound,ThinPartEllipseDomain.major,
    ThinPartEllipseDomain.minor,abs_of_pos Real.pi_pos] at h
  rw [abs_of_nonneg (by positivity : (0:ℝ)≤Real.pi/4/2)] at h
  constructor <;> linarith [Real.pi_pos,Real.pi_lt_four]

theorem product_admission (p : CP) (hp : p∈productDomain) :
    p∈safe ∧ ‖z p‖≤1/10 ∧ ‖zs p‖≤1/10 := by
  have ha := angular_ellipse_bounds p.2 hp.2
  have ht := angle_strip p.2 ha.1 ha.2
  exact norm_admission p ht.1 (radial_ellipse_bound p.1 hp.1) ht.2

theorem density_domain : productDomain⊆ThinPartVertexEllipseNeighborhood.densityDomain := by
  intro p hp
  exact ThinPartVertexComplexDisk.complex_disk_subset (product_admission p hp)

theorem density_analytic : AnalyticOnNhd ℂ ThinPartVertexHypergeometric.density productDomain := by
  intro p hp
  have ha := product_admission p hp
  exact ThinPartVertexComplexDisk.density_analytic p ha.1 ha.2.1 ha.2.2

theorem density_ne (p : CP) (hp : p∈productDomain) : ThinPartVertexHypergeometric.density p≠0 := by
  have ha := product_admission p hp
  exact ThinPartVertexComplexDisk.density_ne p ha.1 ha.2.1 ha.2.2

theorem denominator_lower (p : CP) (hp : p∈productDomain) :
    ThinPartVertexChartConstants.cA*(13/90)<
      ‖ThinPartVertexDensityFactor.denominator ThinPartVertexChartConstants.cA
        ThinPartVertexChartConstants.cB ThinPartVertexHypergeometric.h ThinPartVertexHypergeometric.H p‖ := by
  have ha := product_admission p hp
  exact ThinPartVertexComplexDisk.denominator_lower p ha.1 ha.2.1 ha.2.2

theorem finite_residual_analytic {ι : Type*} (s : Finset ι) (coef : ι → ℂ)
    (a b : ι → ℕ) (c d : ι → Fin 2) (i j k : Fin 3) (sigma : ℂ) :
    AnalyticOnNhd ℂ (ThinPartVertexResidualDensity.residual ThinPartVertexHypergeometric.density sigma
      (ThinPartComplexResidual.finiteTrial s coef a b c d i j k)) productDomain := by
  intro p hp
  have ha := product_admission p hp
  exact ThinPartVertexComplexDisk.finite_residual_analytic s coef a b c d i j k sigma p ha.1 ha.2.1 ha.2.2

/-- A genuinely nonreal source in the full two-dimensional filled product. -/
theorem nonreal_model :
    let p : CP := (I/2000,(Real.pi/8:ℂ))
    p∈productDomain ∧ 0<p.1.im ∧
      AnalyticAt ℂ ThinPartVertexHypergeometric.density p ∧ ThinPartVertexHypergeometric.density p≠0 := by
  dsimp only
  let p : CP := (I/2000,(Real.pi/8:ℂ))
  have hp : p∈productDomain := by
    constructor
    · refine ⟨0,2/3,?_,?_,?_⟩ <;> norm_num [p,ThinPartEllipseDomain.major,ThinPartEllipseDomain.minor]
    · refine ⟨0,0,?_,?_,?_⟩ <;> simp [p,ThinPartEllipseDomain.major,ThinPartEllipseDomain.minor] <;> ring
  exact ⟨hp,by norm_num [p],density_analytic p hp,density_ne p hp⟩

theorem product_compact : IsCompact productDomain := by
  unfold productDomain
  have hd : -(1/1000:ℝ)<(1/1000:ℝ) := by norm_num
  have hp : (0:ℝ)<Real.pi/4 := by positivity
  exact (Metric.isCompact_of_isClosed_isBounded
    (ThinPartEllipseCorrection.ellipse_closed _ _ 2 hd (by norm_num))
    (ThinPartEllipseCorrection.ellipse_bounded _ _ 2 hd (by norm_num))).prod
    (Metric.isCompact_of_isClosed_isBounded
      (ThinPartEllipseCorrection.ellipse_closed _ _ (11/10) hp (by norm_num))
      (ThinPartEllipseCorrection.ellipse_bounded _ _ (11/10) hp (by norm_num)))

theorem endpoint_margin : ThinPartEllipseEndpoint.margin 0 (Real.pi/4) (11/10)=Real.pi/1760 := by
  norm_num [ThinPartEllipseEndpoint.margin,ThinPartEllipseDomain.major]
  ring

/-- A true finite sup bound exists for each residual on the common full domain;
the same M controls the exact upper-angle endpoint correction. -/
theorem residual_control {ι : Type*} (s : Finset ι) (coef : ι → ℂ) (a b : ι → ℕ) (c d : ι → Fin 2)
    (i j k : Fin 3) (sigma : ℂ) :
    let F := ThinPartVertexResidualDensity.residual ThinPartVertexHypergeometric.density sigma
      (ThinPartComplexResidual.finiteTrial s coef a b c d i j k)
    ∃ M : ℝ,0≤M ∧ (∀ p∈productDomain,‖F p‖≤M) ∧
      ∀ t : ℝ,|t-Real.pi/4|≤ThinPartEllipseEndpoint.margin 0 (Real.pi/4) (11/10) →
      ‖(∫ x in (-(1/1000:ℝ))..(1/1000:ℝ),
          ∫ y in (0:ℝ)..t,F (x,y))-
        (∫ x in (-(1/1000:ℝ))..(1/1000:ℝ),
          ∫ y in (0:ℝ)..(Real.pi/4),F (x,y))‖≤
        |t-Real.pi/4| *((1/1000:ℝ)-(-(1/1000:ℝ)))*M := by
  dsimp only
  let F := ThinPartVertexResidualDensity.residual ThinPartVertexHypergeometric.density sigma
    (ThinPartComplexResidual.finiteTrial s coef a b c d i j k)
  have hF : AnalyticOnNhd ℂ F (productDomain) :=
    ThinPartVertexResidualDensity.finite_residual_on s coef a b c d i j k _ sigma _
      (fun p hp => (density_domain hp).1) (fun p hp => (density_domain hp).2.1) (fun p hp => (density_domain hp).2.2)
  obtain ⟨M,hM⟩ := (product_compact).exists_bound_of_continuousOn hF.continuousOn
  have hb : ∀ p∈productDomain,‖F p‖≤max M 0 := fun p hp => (hM p hp).trans (le_max_left _ _)
  refine ⟨max M 0,le_max_right _ _,hb,?_⟩
  intro t ht
  have hd : -(1/1000:ℝ)<(1/1000:ℝ) := by
    linarith [(by norm_num : (0:ℝ)<1/10)]
  have hp : (0:ℝ)<Real.pi/4 := by positivity
  have hmix : (Complex.ofReal '' Icc (-(1/1000:ℝ)) (1/1000:ℝ)) ×ˢ
      ThinPartEllipseDomain.ellipse 0 (Real.pi/4) (11/10)⊆productDomain := by
    rintro p ⟨⟨x,hx,he⟩,hy⟩
    exact ⟨he ▸ ThinPartEllipseDomain.real_segment _ _ 2 x hd (by norm_num) hx,hy⟩
  exact ThinPartVertexResidualDensity.finite_residual_correction s coef a b c d i j k _ sigma
    _ _ _ _ (11/10) t (max M 0) hd hp (by norm_num)
    (fun p hp => (density_domain (hmix hp)).1) (fun p hp => (density_domain (hmix hp)).2.1)
    (fun p hp => (density_domain (hmix hp)).2.2)
    (fun x hx z hz => hb (x,z) ⟨ThinPartEllipseDomain.real_segment _ _ 2 x hd (by norm_num) hx,
      (ThinPartEllipseCorrection.ellipse_closed _ _ (11/10) hp (by norm_num)).frontier_subset hz⟩) ht

end Bolza.ThinPartVertexEffectiveEllipse
