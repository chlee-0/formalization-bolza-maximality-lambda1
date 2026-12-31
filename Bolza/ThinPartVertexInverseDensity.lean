/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartVertexEffectiveEllipse

/-! Quantitative inverse bounds for the literal actual vertex density.
No numerical Gamma enclosure or physical metric identification is assumed. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
namespace Bolza.ThinPartVertexInverseDensity
open Set Complex
open ThinPartVertexDensityFactor (A B lead z zs gg cutProduct pairedRoot power denominator)
open ThinPartVertexChartConstants (cA cB k3)
open ThinPartVertexHypergeometric (h H)
local notation "CP" => ℂ × ℂ

theorem A_upper (w : ℂ) (hw : ‖w‖≤1/10) : ‖A w‖≤2 := by
  have hb : ‖A w‖≤‖w‖^8+14*‖w‖^4+1 := by
    unfold A
    have h1 := norm_add_le (w^8) (14*w^4)
    have h2 := norm_add_le (w^8+14*w^4) (1:ℂ)
    norm_num only [norm_mul,norm_pow,Complex.norm_ofNat,norm_one] at h1 h2
    linarith
  have h4 := pow_le_pow_left₀ (norm_nonneg w) hw 4
  have h8 := pow_le_pow_left₀ (norm_nonneg w) hw 8
  norm_num at h4 h8
  linarith

theorem fourth_difference_lower (w : ℂ) (hw : ‖w‖≤1/10) : 9/10≤‖w^4-1‖ := by
  have h := norm_sub_norm_le (1:ℂ) (w^4)
  rw [norm_one,norm_pow,norm_sub_rev] at h
  have h4 := pow_le_pow_left₀ (norm_nonneg w) hw 4
  norm_num at h4
  linarith

theorem lead_lower (w : ℂ) (hw : ‖w‖≤1/10) : 16≤‖lead w‖ := by
  have ha := (ThinPartVertexSmallDisk.exclusions w hw).1
  have hA0 : 0<‖A w‖ := norm_pos_iff.mpr ha
  have hA4 := pow_le_pow_left₀ (norm_nonneg (A w)) (A_upper w hw) 4
  have hd3 := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤9/10) (fourth_difference_lower w hw) 3
  have hB := ThinPartVertexSmallDisk.B_bound w hw
  have hn := mul_le_mul hd3 hB (by norm_num : (0:ℝ)≤9/10)
    (by positivity : (0:ℝ)≤‖w^4-1‖^3)
  rw [ThinPartVertexDensityFactor.lead_factor w ha,norm_div,norm_mul,norm_mul,norm_pow,norm_pow]
  norm_num
  apply (le_div_iff₀ (by positivity : 0<‖A w‖^4)).2
  nlinarith

/-- The norm of any actual real-exponent principal exp-log power. -/
theorem power_norm (w : ℂ) (alpha : ℝ) :
    ‖power w (alpha:ℂ)‖=ThinPartVertexRealDensity.realPower ‖w‖ alpha := by
  rw [power,Complex.norm_exp]
  unfold ThinPartVertexRealDensity.realPower
  congr 1
  simp [Complex.mul_re,Complex.log_re]

theorem gg_bounds (p : CP) (hz : ‖z p‖≤1/10) (hs : ‖zs p‖≤1/10) :
    1≤‖gg p‖ ∧ ‖gg p‖≤65536 := by
  have hb := ThinPartVertexComplexDisk.gg_close p hz hs
  have ht := norm_sub_norm_le (11664:ℂ) (gg p)
  rw [norm_sub_rev] at ht
  norm_num at ht
  constructor
  · linarith
  · rw [gg,norm_mul]
    have h := mul_le_mul (ThinPartVertexSmallDisk.g_bound _ hz)
      (ThinPartVertexSmallDisk.g_bound _ hs) (norm_nonneg _) (by norm_num : (0:ℝ)≤256)
    norm_num at h
    exact h

/-- A conservative explicit lower bound for the negative seventh-eighth power. -/
theorem negative_power_lower (p : CP) (hz : ‖z p‖≤1/10) (hs : ‖zs p‖≤1/10) :
    1/65536≤‖power (gg p) (-7/8)‖ := by
  have hx := gg_bounds p hz hs
  have hx0 : 0<‖gg p‖ := by linarith [hx.1]
  have hl0 : 0≤Real.log ‖gg p‖ := Real.log_nonneg hx.1
  have hl := Real.log_le_log hx0 hx.2
  have he : (1/65536:ℝ)=Real.exp (-Real.log 65536) := by
    rw [Real.exp_neg,Real.exp_log (by norm_num)]
    norm_num
  rw [show (-7/8:ℂ)=((-7/8:ℝ):ℂ) by norm_num,power_norm,he]
  unfold ThinPartVertexRealDensity.realPower
  exact Real.exp_le_exp.mpr (by linarith)

theorem cut_power_upper (p : CP) (hz : ‖z p‖≤1/10) (hs : ‖zs p‖≤1/10) :
    ‖power (cutProduct p) (1/2)‖≤2 := by
  have hb := ThinPartVertexComplexDisk.cutProduct_close p hz hs
  have hnorm : ‖cutProduct p‖≤4 := by
    have ht := norm_sub_le (cutProduct p-1) (-1:ℂ)
    norm_num at ht
    linarith
  have hx0 : 0<‖cutProduct p‖ := norm_pos_iff.mpr
    (Complex.slitPlane_ne_zero (ThinPartVertexComplexDisk.cutProduct_slit p hz hs))
  have hl := Real.log_le_log hx0 hnorm
  have he : Real.log (4:ℝ)=2*Real.log 2 := by
    have h := Real.log_pow (2:ℝ) 2
    norm_num at h
    linarith
  rw [show (1/2:ℂ)=((1/2:ℝ):ℂ) by norm_num,power_norm]
  unfold ThinPartVertexRealDensity.realPower
  calc
    _ ≤ Real.exp (Real.log 2) := Real.exp_le_exp.mpr (by rw [he] at hl;linarith)
    _ = 2 := Real.exp_log (by norm_num)

theorem h_upper (w : ℂ) (hw : ‖w‖≤1/4) : ‖h w‖≤4/3 := by
  have ht := norm_sub_le (h w-1) (-1:ℂ)
  norm_num at ht
  linarith [ThinPartVertexDenominator.h_quarter w hw]

theorem denominator_upper (p : CP) (hp : p∈ThinPartComplexVertex.safe)
    (hz : ‖z p‖≤1/10) (hs : ‖zs p‖≤1/10) :
    ‖denominator cA cB h H p‖≤3*cA := by
  have hca := ThinPartVertexChartConstants.cA_pos
  have ht := ThinPartVertexSmallDisk.argument_bound _ hz
  have hts := ThinPartVertexSmallDisk.argument_bound _ hs
  have hh := h_upper _ ht
  have hhs := h_upper _ hts
  have hH := ThinPartVertexDenominator.H_upper _ ht
  have hHs := ThinPartVertexDenominator.H_upper _ hts
  have hr := ThinPartVertexComplexDisk.pairedRoot_bound p hp (1/10) (by norm_num) le_rfl hz hs
  norm_num at hr
  change ‖h (ThinPartVertexDensityFactor.zeta p)‖≤4/3 at hh
  change ‖h (ThinPartVertexDensityFactor.zetas p)‖≤4/3 at hhs
  change ‖H (ThinPartVertexDensityFactor.zeta p)‖≤4/3 at hH
  change ‖H (ThinPartVertexDensityFactor.zetas p)‖≤4/3 at hHs
  have hc := ThinPartVertexComplexDisk.coefficient_bound.le
  have hnorm := norm_add_le ((cA:ℂ)*h (ThinPartVertexDensityFactor.zeta p)*h (ThinPartVertexDensityFactor.zetas p))
    ((cB:ℂ)*pairedRoot p*H (ThinPartVertexDensityFactor.zeta p)*H (ThinPartVertexDensityFactor.zetas p))
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hca] at hnorm
  change ‖denominator cA cB h H p‖≤_ at hnorm
  have hfirst : cA*‖h (ThinPartVertexDensityFactor.zeta p)‖*‖h (ThinPartVertexDensityFactor.zetas p)‖≤cA*(4/3)*(4/3) := by
    gcongr
  have hsecond : |cB| *‖pairedRoot p‖*‖H (ThinPartVertexDensityFactor.zeta p)‖*‖H (ThinPartVertexDensityFactor.zetas p)‖≤
      (cA*(27/64))*(2/5)*(4/3)*(4/3) := by
    gcongr
  nlinarith

/-- Explicit actual density inverse bound on the independent complex source disks. -/
theorem inverse_bound (p : CP) (hp : p∈ThinPartComplexVertex.safe)
    (hz : ‖z p‖≤1/10) (hs : ‖zs p‖≤1/10) :
    ‖(ThinPartVertexHypergeometric.density p)⁻¹‖≤1152*cA^2/k3^2 := by
  have hk := ThinPartVertexChartConstants.k3_pos
  let numer : ℂ := 4*(k3:ℂ)^2*power (gg p) (-7/8)*lead (z p)*lead (zs p)
  let denom : ℂ := (denominator cA cB h H p)^2*power (cutProduct p) (1/2)
  have hn : k3^2/64≤‖numer‖ := by
    dsimp only [numer]
    rw [norm_mul,norm_mul,norm_mul,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hk]
    norm_num
    have hb : 4*k3^2*(1/65536)*16*16≤4*k3^2*‖power (gg p) (-7/8)‖*‖lead (z p)‖*‖lead (zs p)‖ := by
      gcongr
      · exact negative_power_lower p hz hs
      · exact lead_lower _ hz
      · exact lead_lower _ hs
    nlinarith
  have hd : ‖denom‖≤18*cA^2 := by
    dsimp only [denom]
    rw [norm_mul,norm_pow]
    have hd2 := pow_le_pow_left₀ (norm_nonneg _) (denominator_upper p hp hz hs) 2
    have hm := mul_le_mul hd2 (cut_power_upper p hz hs) (norm_nonneg _) (by positivity : (0:ℝ)≤(3*cA)^2)
    nlinarith
  have hn0 : 0<‖numer‖ := (by positivity : 0<k3^2/64).trans_le hn
  have he : ThinPartVertexHypergeometric.density p=numer/denom := rfl
  rw [he,inv_div,norm_div]
  apply (div_le_iff₀ hn0).2
  have hm := mul_le_mul_of_nonneg_left hn (by positivity : (0:ℝ)≤1152*cA^2/k3^2)
  have hcancel : (1152*cA^2/k3^2)*(k3^2/64)=18*cA^2 := by field_simp;ring
  rw [hcancel] at hm
  linarith

/-- The proved explicit filled product needs no supplied source bounds. -/
theorem ellipse_inverse_bound (p : CP) (hp : p∈ThinPartVertexEffectiveEllipse.productDomain) :
    ‖(ThinPartVertexHypergeometric.density p)⁻¹‖≤1152*cA^2/k3^2 := by
  have ha := ThinPartVertexEffectiveEllipse.product_admission p hp
  exact inverse_bound p ha.1 ha.2.1 ha.2.2

/-- Equivalent explicit positive lower bound for the actual density norm. -/
theorem density_lower (p : CP) (hp : p∈ThinPartComplexVertex.safe)
    (hz : ‖z p‖≤1/10) (hs : ‖zs p‖≤1/10) :
    k3^2/(1152*cA^2)≤‖ThinPartVertexHypergeometric.density p‖ := by
  have hk := ThinPartVertexChartConstants.k3_pos
  have hc := ThinPartVertexChartConstants.cA_pos
  have hP : 0<‖ThinPartVertexHypergeometric.density p‖ :=
    norm_pos_iff.mpr (ThinPartVertexComplexDisk.density_ne p hp hz hs)
  have hi := inverse_bound p hp hz hs
  rw [norm_inv,inv_eq_one_div] at hi
  have hm := (div_le_iff₀ hP).mp hi
  have he : (1152*cA^2/k3^2)*‖ThinPartVertexHypergeometric.density p‖=
      (1152*cA^2*‖ThinPartVertexHypergeometric.density p‖)/k3^2 := by ring
  rw [he] at hm
  have hm2 := (le_div_iff₀ (sq_pos_of_pos hk)).mp hm
  apply (div_le_iff₀ (by positivity : 0<1152*cA^2)).2
  nlinarith

theorem ellipse_density_lower (p : CP) (hp : p∈ThinPartVertexEffectiveEllipse.productDomain) :
    k3^2/(1152*cA^2)≤‖ThinPartVertexHypergeometric.density p‖ := by
  have ha := ThinPartVertexEffectiveEllipse.product_admission p hp
  exact density_lower p ha.1 ha.2.1 ha.2.2

/-- Nonzero actual nonreal source with the same explicit inverse bound. -/
theorem nonreal_model :
    let p : CP := (I/2000,(Real.pi/8:ℂ))
    0<p.1.im ∧ ThinPartVertexHypergeometric.density p≠0 ∧
      ‖(ThinPartVertexHypergeometric.density p)⁻¹‖≤1152*cA^2/k3^2 := by
  dsimp only
  have hm := ThinPartVertexEffectiveEllipse.nonreal_model
  exact ⟨hm.2.1,hm.2.2.2,ellipse_inverse_bound _ hm.1⟩

end Bolza.ThinPartVertexInverseDensity
