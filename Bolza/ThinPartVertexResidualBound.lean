/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartVertexInverseDensity

/-! Explicit density upper bound and actual finite residual norm budget.
Trial value/continued-Laplacian bounds and numerical Gamma enclosures stay explicit. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
namespace Bolza.ThinPartVertexResidualBound
open Set Complex MeasureTheory
open ThinPartVertexDensityFactor (A B lead z zs gg cutProduct power denominator)
open ThinPartVertexChartConstants (cA cB k3)
open ThinPartVertexHypergeometric (h H density)
open ThinPartComplexVertex (height data safe)
local notation "CP" => ℂ × ℂ
local notation "CW" => (Fin 3 → ℂ) × (Fin 3 → ℂ)
local notation "D" => ThinPartVertexEffectiveEllipse.productDomain

theorem B_upper (w : ℂ) (hw : ‖w‖≤1/10) : ‖B w‖≤11/10 := by
  have h4 := pow_le_pow_left₀ (norm_nonneg w) hw 4
  have h8 := pow_le_pow_left₀ (norm_nonneg w) hw 8
  have h12 := pow_le_pow_left₀ (norm_nonneg w) hw 12
  have h1 := norm_sub_le (w^12) (33*w^8)
  have h2 := norm_sub_le (w^12-33*w^8) (33*w^4)
  have h3 := norm_add_le (w^12-33*w^8-33*w^4) (1:ℂ)
  norm_num only [norm_mul,norm_pow,Complex.norm_ofNat,norm_one] at h1 h2 h3
  norm_num at h4 h8 h12
  unfold B
  linarith

theorem fourth_difference_upper (w : ℂ) (hw : ‖w‖≤1/10) : ‖w^4-1‖≤11/10 := by
  have ht := norm_sub_le (w^4) (1:ℂ)
  rw [norm_pow,norm_one] at ht
  have h4 := pow_le_pow_left₀ (norm_nonneg w) hw 4
  norm_num at h4
  linarith

theorem lead_upper (w : ℂ) (hw : ‖w‖≤1/10) : ‖lead w‖≤1024 := by
  have ha := (ThinPartVertexSmallDisk.exclusions w hw).1
  have hA := ThinPartVertexSmallDisk.A_bound w hw
  have hA4 := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤9/10) hA 4
  have hdiff3 := pow_le_pow_left₀ (norm_nonneg _) (fourth_difference_upper w hw) 3
  have hB := B_upper w hw
  have hn := mul_le_mul hdiff3 hB (norm_nonneg _) (by positivity : (0:ℝ)≤(11/10)^3)
  rw [ThinPartVertexDensityFactor.lead_factor w ha,norm_div,norm_mul,norm_mul,norm_pow,norm_pow]
  norm_num
  apply (div_le_iff₀ (by positivity : 0<‖A w‖^4)).2
  nlinarith

theorem negative_power_upper (p : CP) (hz : ‖z p‖≤1/10) (hs : ‖zs p‖≤1/10) :
    ‖power (gg p) (-7/8)‖≤1 := by
  have hl := Real.log_nonneg (ThinPartVertexInverseDensity.gg_bounds p hz hs).1
  rw [show (-7/8:ℂ)=((-7/8:ℝ):ℂ) by norm_num,ThinPartVertexInverseDensity.power_norm]
  unfold ThinPartVertexRealDensity.realPower
  exact Real.exp_le_one_iff.mpr (by linarith)

theorem cut_power_lower (p : CP) (hz : ‖z p‖≤1/10) (hs : ‖zs p‖≤1/10) :
    1/2≤‖power (cutProduct p) (1/2)‖ := by
  have hb := ThinPartVertexComplexDisk.cutProduct_close p hz hs
  have ht := norm_sub_norm_le (1:ℂ) (cutProduct p)
  rw [norm_one,norm_sub_rev] at ht
  have hn : (1/4:ℝ)≤‖cutProduct p‖ := by linarith
  have hl := Real.log_le_log (by norm_num : (0:ℝ)<1/4) hn
  have he : Real.log (1/4:ℝ)= -2*Real.log 2 := by
    rw [show (1/4:ℝ)=(2^2)⁻¹ by norm_num,Real.log_inv,Real.log_pow]
    norm_num
  rw [he] at hl
  rw [show (1/2:ℂ)=((1/2:ℝ):ℂ) by norm_num,ThinPartVertexInverseDensity.power_norm]
  unfold ThinPartVertexRealDensity.realPower
  calc
    _ = Real.exp (-Real.log 2) := by rw [Real.exp_neg,Real.exp_log (by norm_num)];norm_num
    _ ≤ _ := Real.exp_le_exp.mpr (by linarith)

/-- Actual source density upper bound, explicit in the proved Gamma constants. -/
theorem density_upper (p : CP) (hp : p∈safe) (hz : ‖z p‖≤1/10) (hs : ‖zs p‖≤1/10) :
    ‖density p‖≤(2:ℝ)^29*k3^2/cA^2 := by
  have hk := ThinPartVertexChartConstants.k3_pos
  have hc := ThinPartVertexChartConstants.cA_pos
  let numer : ℂ := 4*(k3:ℂ)^2*power (gg p) (-7/8)*lead (z p)*lead (zs p)
  let denom : ℂ := (denominator cA cB h H p)^2*power (cutProduct p) (1/2)
  have hn : ‖numer‖≤(2:ℝ)^22*k3^2 := by
    dsimp only [numer]
    rw [norm_mul,norm_mul,norm_mul,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hk]
    norm_num
    have hm : 4*k3^2*‖power (gg p) (-7/8)‖*‖lead (z p)‖*‖lead (zs p)‖≤4*k3^2*1*1024*1024 := by
      gcongr
      · exact negative_power_upper p hz hs
      · exact lead_upper _ hz
      · exact lead_upper _ hs
    nlinarith
  have hD : cA/8≤‖denominator cA cB h H p‖ := by
    have ht := ThinPartVertexComplexDisk.denominator_lower p hp hz hs
    nlinarith
  have hd : cA^2/128≤‖denom‖ := by
    dsimp only [denom]
    rw [norm_mul,norm_pow]
    have hD2 := pow_le_pow_left₀ (by positivity : (0:ℝ)≤cA/8) hD 2
    have hm := mul_le_mul hD2 (cut_power_lower p hz hs) (by norm_num : (0:ℝ)≤1/2)
      (sq_nonneg ‖denominator cA cB h H p‖)
    nlinarith
  have hd0 : 0<‖denom‖ := (by positivity : 0<cA^2/128).trans_le hd
  have he : density p=numer/denom := rfl
  rw [he,norm_div]
  apply (div_le_iff₀ hd0).2
  have hm := mul_le_mul_of_nonneg_left hd (by positivity : (0:ℝ)≤(2:ℝ)^29*k3^2/cA^2)
  have hcanc : ((2:ℝ)^29*k3^2/cA^2)*(cA^2/128)=(2:ℝ)^22*k3^2 := by field_simp;ring
  rw [hcanc] at hm
  linarith

theorem ellipse_density_upper (p : CP) (hp : p∈D) :
    ‖density p‖≤(2:ℝ)^29*k3^2/cA^2 := by
  have ha := ThinPartVertexEffectiveEllipse.product_admission p hp
  exact density_upper p ha.1 ha.2.1 ha.2.2

/-- Principal-height positivity controls the actual coefficient of flatExtension. -/
theorem height_ratio (p : CP) : ‖height p/(height p+1)‖≤1 := by
  have hr := ThinPartVertexEffectiveEllipse.root_re_nonneg (ThinPartComplexVertex.radicand p)
  change 0≤(height p).re at hr
  have hn : ‖height p‖≤‖height p+1‖ := by
    have h1 := Complex.sq_norm (height p)
    have h2 := Complex.sq_norm (height p+1)
    simp only [normSq_apply,add_re,add_im,one_re,one_im,add_zero] at h1 h2
    nlinarith [norm_nonneg (height p),norm_nonneg (height p+1)]
  rw [norm_div]
  exact (div_le_one (by linarith [ThinPartVertexEffectiveEllipse.height_denominator p])).2 hn

theorem ellipse_height_lower (p : CP) (hp : p∈D) : 1/2≤‖height p‖ := by
  have ha := ThinPartVertexEffectiveEllipse.angular_ellipse_bounds p.2 hp.2
  have ht := (ThinPartVertexEffectiveEllipse.angle_strip p.2 ha.1 ha.2).2
  have hs := ThinPartVertexEffectiveEllipse.radial_ellipse_bound p.1 hp.1
  have hb : ‖p.1*tan p.2‖≤(2/25:ℝ) := by
    rw [norm_mul]
    have hm := mul_le_mul hs ht (norm_nonneg _) (by norm_num : (0:ℝ)≤1/250)
    nlinarith
  have hn := norm_add_le (p.1^2) ((p.1*tan p.2)^2)
  rw [norm_pow,norm_pow] at hn
  have hs2 := pow_le_pow_left₀ (norm_nonneg _) hs 2
  have hb2 := pow_le_pow_left₀ (norm_nonneg _) hb 2
  have he : ‖ThinPartComplexVertex.radicand p-1‖≤1/100 := by
    change ‖1+p.1^2+(p.1*tan p.2)^2-1‖≤1/100
    rw [show (1:ℂ)+p.1^2+(p.1*tan p.2)^2-1=p.1^2+(p.1*tan p.2)^2 by ring]
    nlinarith
  have hd := norm_sub_norm_le (1:ℂ) (ThinPartComplexVertex.radicand p)
  rw [norm_one,norm_sub_rev] at hd
  have hsq := congrArg norm (ThinPartComplexVertex.height_sq p (ThinPartVertexEffectiveEllipse.product_admission p hp).1)
  rw [norm_pow] at hsq
  nlinarith [norm_nonneg (height p)]

theorem ellipse_cosine_lower (p : CP) (hp : p∈D) : 1/2≤‖cos p.2‖ := by
  have ha := ThinPartVertexEffectiveEllipse.angular_ellipse_bounds p.2 hp.2
  have hc := ThinPartEllipseDomain.strip_cosine p.2 (Real.pi/3)
    (by positivity) (by linarith [Real.pi_pos]) ha.1
  rw [Real.cos_pi_div_three,Complex.normSq_eq_norm_sq] at hc
  nlinarith [norm_nonneg (cos p.2)]

/-- Exact literal geometric factor; all cancellations use actual safe denominators. -/
theorem geometric_factor (p : CP) (hp : p∈safe) :
    (height p+1)*ThinPartVertexResidualDensity.conf p*ThinPartVertexResidualDensity.core p=
      1/(height p*(height p+1)*cos p.2) := by
  have hn := (ThinPartComplexVertex.denominators p hp).1
  have hn1 := (ThinPartComplexVertex.denominators p hp).2.1
  rw [ThinPartVertexResidualDensity.conf_height p hp,ThinPartVertexResidualDensity.core,
    ←ThinPartVertexResidualDensity.height_radius p hp]
  field_simp [hn,hn1,hp.1] <;> ring

theorem ellipse_geometric_upper (p : CP) (hp : p∈D) :
    ‖(height p+1)*ThinPartVertexResidualDensity.conf p*ThinPartVertexResidualDensity.core p‖≤4 := by
  rw [geometric_factor p (ThinPartVertexEffectiveEllipse.product_admission p hp).1,norm_div,norm_one,norm_mul,norm_mul]
  have hn := ellipse_height_lower p hp
  have hn1 := ThinPartVertexEffectiveEllipse.height_denominator p
  have hc := ellipse_cosine_lower p hp
  have hm : (1/4:ℝ)≤‖height p‖*‖height p+1‖*‖cos p.2‖ := by
    have h1 := mul_le_mul hn hn1 (by norm_num : (0:ℝ)≤1) (norm_nonneg _)
    have h2 := mul_le_mul h1 hc (by norm_num : (0:ℝ)≤1/2) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    nlinarith
  apply (div_le_iff₀ (by linarith : 0<‖height p‖*‖height p+1‖*‖cos p.2‖)).2
  linarith

/-- Explicit residual norm budget; the two actual trial bounds remain inputs. -/
def budget (sigma : ℂ) (L F : ℝ) : ℝ :=
  4608*cA^2/k3^2*(L+‖sigma‖*((2:ℝ)^29*k3^2/cA^2)*F)^2

theorem budget_nonneg (sigma : ℂ) (L F : ℝ) : 0≤budget sigma L F := by
  unfold budget
  positivity

theorem residual_bound (F : CW → ℂ) (sigma : ℂ) (L0 F0 : ℝ) (hL : 0≤L0) (hF : 0≤F0)
    (p : CP) (hp : p∈D) (hflat : ‖ThinPartComplexResidual.flatExtension F p‖≤L0)
    (hval : ‖F (data p)‖≤F0) :
    ‖ThinPartVertexResidualDensity.residual density sigma F p‖≤budget sigma L0 F0 := by
  have hc := ThinPartVertexChartConstants.cA_pos
  have hk := ThinPartVertexChartConstants.k3_pos
  have hU : 0≤(2:ℝ)^29*k3^2/cA^2 := by positivity
  have hV : 0≤1152*cA^2/k3^2 := by positivity
  let inner : ℂ := -height p/(height p+1)*ThinPartComplexResidual.flatExtension F p+
    sigma*density p*F (data p)
  have hinner : ‖inner‖≤L0+‖sigma‖*((2:ℝ)^29*k3^2/cA^2)*F0 := by
    have ht : ‖inner‖≤‖height p/(height p+1)‖*‖ThinPartComplexResidual.flatExtension F p‖+
        ‖sigma‖*‖density p‖*‖F (data p)‖ := by
      simpa only [inner,neg_div,norm_mul,norm_neg] using
        norm_add_le (-height p/(height p+1)*ThinPartComplexResidual.flatExtension F p)
          (sigma*density p*F (data p))
    have hfirst : ‖height p/(height p+1)‖*‖ThinPartComplexResidual.flatExtension F p‖≤1*L0 :=
      mul_le_mul (height_ratio p) hflat (norm_nonneg _) (by norm_num)
    have hsecond : ‖sigma‖*‖density p‖*‖F (data p)‖≤‖sigma‖*((2:ℝ)^29*k3^2/cA^2)*F0 := by
      gcongr
      exact ellipse_density_upper p hp
    linarith
  have he : ThinPartVertexResidualDensity.residual density sigma F p=
      inner^2*((height p+1)*ThinPartVertexResidualDensity.conf p*ThinPartVertexResidualDensity.core p)*(density p)⁻¹ := by
    unfold ThinPartVertexResidualDensity.residual inner
    ring
  rw [he,norm_mul,norm_mul,norm_pow]
  have h1 := pow_le_pow_left₀ (norm_nonneg _) hinner 2
  have h2 := mul_le_mul h1 (ellipse_geometric_upper p hp) (norm_nonneg _) (sq_nonneg _)
  have h3 := mul_le_mul h2 (ThinPartVertexInverseDensity.ellipse_inverse_bound p hp)
    (norm_nonneg _) (by positivity : (0:ℝ)≤(L0+‖sigma‖*((2:ℝ)^29*k3^2/cA^2)*F0)^2*4)
  unfold budget
  convert h3 using 1 <;> ring

theorem finite_residual_bound {ι : Type*} (s : Finset ι) (coef : ι → ℂ)
    (a b : ι → ℕ) (c d : ι → Fin 2) (i j k : Fin 3) (sigma : ℂ) (L0 F0 : ℝ)
    (hL : 0≤L0) (hF : 0≤F0)
    (hflat : ∀ p∈D,‖ThinPartComplexResidual.flatExtension (ThinPartComplexResidual.finiteTrial s coef a b c d i j k) p‖≤L0)
    (hval : ∀ p∈D,‖ThinPartComplexResidual.finiteTrial s coef a b c d i j k (data p)‖≤F0) :
    ∀ p∈D,‖ThinPartVertexResidualDensity.residual density sigma
      (ThinPartComplexResidual.finiteTrial s coef a b c d i j k) p‖≤budget sigma L0 F0 := by
  intro p hp
  exact residual_bound _ sigma L0 F0 hL hF p hp (hflat p hp) (hval p hp)

/-- The explicit budget controls the actual angle endpoint correction. -/
theorem endpoint_correction {ι : Type*} (s : Finset ι) (coef : ι → ℂ)
    (a b : ι → ℕ) (c d : ι → Fin 2) (i j k : Fin 3) (sigma : ℂ) (L0 F0 : ℝ)
    (hL : 0≤L0) (hF : 0≤F0)
    (hflat : ∀ p∈D,‖ThinPartComplexResidual.flatExtension (ThinPartComplexResidual.finiteTrial s coef a b c d i j k) p‖≤L0)
    (hval : ∀ p∈D,‖ThinPartComplexResidual.finiteTrial s coef a b c d i j k (data p)‖≤F0)
    (t : ℝ) (ht : |t-Real.pi/4|≤Real.pi/1760) :
    let F := ThinPartVertexResidualDensity.residual density sigma
      (ThinPartComplexResidual.finiteTrial s coef a b c d i j k)
    ‖(∫ x in (-(1/1000:ℝ))..(1/1000:ℝ),∫ y in (0:ℝ)..t,F (x,y))-
      (∫ x in (-(1/1000:ℝ))..(1/1000:ℝ),∫ y in (0:ℝ)..(Real.pi/4),F (x,y))‖≤
      |t-Real.pi/4| *((1/1000:ℝ)-(-(1/1000:ℝ)))*budget sigma L0 F0 := by
  dsimp only
  have hd : -(1/1000:ℝ)<(1/1000:ℝ) := by norm_num
  have ha : (0:ℝ)<Real.pi/4 := by positivity
  have hr : (1:ℝ)<11/10 := by norm_num
  have hmix : (Complex.ofReal '' Icc (-(1/1000:ℝ)) (1/1000:ℝ)) ×ˢ
      ThinPartEllipseDomain.ellipse 0 (Real.pi/4) (11/10)⊆D := by
    rintro p ⟨⟨x,hx,he⟩,hy⟩
    exact ⟨he ▸ ThinPartEllipseDomain.real_segment _ _ 2 x hd (by norm_num) hx,hy⟩
  have ht1 : |t-Real.pi/4|≤ThinPartEllipseEndpoint.margin 0 (Real.pi/4) (11/10) := by
    rwa [ThinPartVertexEffectiveEllipse.endpoint_margin]
  exact ThinPartVertexResidualDensity.finite_residual_correction s coef a b c d i j k _ sigma
    _ _ _ _ (11/10) t (budget sigma L0 F0) hd ha hr
    (fun p hp => (ThinPartVertexEffectiveEllipse.product_admission p (hmix hp)).1)
    (fun p hp => ThinPartVertexEffectiveEllipse.density_analytic p (hmix hp))
    (fun p hp => ThinPartVertexEffectiveEllipse.density_ne p (hmix hp))
    (fun x hx z hz => finite_residual_bound s coef a b c d i j k sigma L0 F0 hL hF hflat hval
      (x,z) ⟨ThinPartEllipseDomain.real_segment _ _ 2 x hd (by norm_num) hx,
        (ThinPartEllipseCorrection.ellipse_closed _ _ (11/10) ha hr).frontier_subset hz⟩) ht1

/-- Nonzero actual branch-bearing residual with an explicit norm bound. -/
theorem vertex_model :
    let p := ThinPartComplexVertex.ofReal (0,0)
    let F : CW → ℂ := fun w => w.1 2*w.2 2
    ThinPartVertexResidualDensity.residual density 0 F p≠0 ∧
      ‖ThinPartVertexResidualDensity.residual density 0 F p‖≤2304*cA^2/k3^2 := by
  dsimp only
  have hm := ThinPartVertexHypergeometric.vertex_model
  have hv := ThinPartVertexDensityFactor.vertex_arguments 0
  have hp := ThinPartComplexVertex.ofReal_safe (0,0) (by norm_num)
  have hb := ThinPartVertexInverseDensity.inverse_bound _ hp (by rw [hv.1];norm_num) (by rw [hv.2.1];norm_num)
  refine ⟨hm.2.2.2.1,?_⟩
  rw [ThinPartVertexHypergeometric.vertex_residual_value,div_eq_mul_inv,norm_mul]
  norm_num
  rw [norm_inv] at hb
  calc
    _ ≤ 2*(1152*cA^2/k3^2) := mul_le_mul_of_nonneg_left hb (by norm_num)
    _ = _ := by ring

end Bolza.ThinPartVertexResidualBound
