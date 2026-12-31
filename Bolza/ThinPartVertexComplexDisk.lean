/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartVertexFixedRectangle

/-! Independent complex partner bounds for the actual source and principal powers.
No real-slice conjugation is used in the complex disk admissions. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
namespace Bolza.ThinPartVertexComplexDisk
open Set Complex
open ThinPartVertexDensityFactor (z zs R g gg zeta zetas cutProduct pairedRoot power A)
local notation "CP" => ℂ × ℂ

/-- The independent actual partners multiply to the square of the source radius. -/
theorem partner_product (p : CP) (hp : p∈ThinPartComplexVertex.safe) : z p*zs p=R p^2 := by
  obtain ⟨hz,hs⟩ := ThinPartComplexVertex.source_arguments p hp
  change z p=_ at hz
  change zs p=_ at hs
  have he : Complex.exp (p.2*I)*Complex.exp ((-p.2)*I)=1 := by
    rw [←Complex.exp_add,show p.2*I+(-p.2)*I=0 by ring,Complex.exp_zero]
  rw [hz,hs]
  unfold R ThinPartVertexResidualDensity.radius
  calc
    _ = (p.1/cos p.2/(ThinPartComplexVertex.height p+1))^2*
        (Complex.exp (p.2*I)*Complex.exp ((-p.2)*I)) := by ring
    _ = _ := by rw [he,mul_one]

theorem radius_norm_bound (p : CP) (hp : p∈ThinPartComplexVertex.safe) (eps : ℝ)
    (he : 0≤eps) (hz : ‖z p‖≤eps) (hs : ‖zs p‖≤eps) : ‖R p‖≤eps := by
  have ht := congrArg norm (partner_product p hp)
  rw [norm_mul,norm_pow] at ht
  have hm := mul_le_mul hz hs (norm_nonneg _) he
  nlinarith [norm_nonneg (R p)]

/-- The actual principal exp-log power has this norm even off the real slice. -/
theorem power_norm (w : ℂ) : ‖power w (1/8)‖=
    ThinPartVertexRealDensity.realPower ‖w‖ (1/8) := by
  rw [power,Complex.norm_exp]
  unfold ThinPartVertexRealDensity.realPower
  congr 1
  simp [Complex.mul_re,Complex.log_re]

/-- The real-source root bound extends to independent actual complex partners. -/
theorem pairedRoot_bound (p : CP) (hp : p∈ThinPartComplexVertex.safe) (eps : ℝ)
    (he : 0≤eps) (he1 : eps≤1/10) (hz : ‖z p‖≤eps) (hs : ‖zs p‖≤eps) :
    ‖pairedRoot p‖≤4*eps := by
  have hz1 := hz.trans he1
  have hs1 := hs.trans he1
  have hgz := ThinPartVertexDensityFactor.g_ne _ (ThinPartVertexSmallDisk.exclusions _ hz1).1
    (ThinPartVertexSmallDisk.exclusions _ hz1).2.2
  have hgs := ThinPartVertexDensityFactor.g_ne _ (ThinPartVertexSmallDisk.exclusions _ hs1).1
    (ThinPartVertexSmallDisk.exclusions _ hs1).2.2
  have hn : 0<‖gg p‖ := norm_pos_iff.mpr (mul_ne_zero hgz hgs)
  have hb : ‖gg p‖≤65536 := by
    rw [gg,norm_mul]
    nlinarith [ThinPartVertexSmallDisk.g_bound _ hz1,ThinPartVertexSmallDisk.g_bound _ hs1,
      norm_nonneg (g (z p)),norm_nonneg (g (zs p)),
      mul_le_mul (ThinPartVertexSmallDisk.g_bound _ hz1) (ThinPartVertexSmallDisk.g_bound _ hs1)
        (norm_nonneg _) (by norm_num : (0:ℝ)≤256)]
  have hr := radius_norm_bound p hp eps he hz hs
  rw [pairedRoot,norm_mul,power_norm]
  have ht := ThinPartVertexSmallDisk.realPower_bound _ hn hb
  have hm := mul_le_mul hr ht (ThinPartVertexRealDensity.realPower_pos _ _).le he
  nlinarith

/-- The normalized endpoint amplitude also bounds the actual scalar coefficient. -/
theorem coefficient_bound : |ThinPartVertexChartConstants.cB|<
    ThinPartVertexChartConstants.cA*(27/64) := by
  have hv := ThinPartVertexHTail.endpoint_bounds.2.1
  have hm := ThinPartVertexWholeUnitDenominator.amplitude_scaled_lt
  rw [abs_of_neg ThinPartVertexChartConstants.cB_neg]
  have hp := (neg_pos.mpr ThinPartVertexChartConstants.cB_neg).le
  have hs : (1:ℝ)≤(ThinPartVertexHypergeometric.H 1).re^2 := by nlinarith
  have he := mul_le_mul_of_nonneg_left hs hp
  nlinarith

/-- Actual complex denominator margin with independent tenth-disk partner bounds. -/
theorem denominator_lower (p : CP) (hp : p∈ThinPartComplexVertex.safe)
    (hz : ‖z p‖≤1/10) (hs : ‖zs p‖≤1/10) :
    ThinPartVertexChartConstants.cA*(13/90)<
      ‖ThinPartVertexDensityFactor.denominator ThinPartVertexChartConstants.cA
        ThinPartVertexChartConstants.cB ThinPartVertexHypergeometric.h ThinPartVertexHypergeometric.H p‖ := by
  have ht := ThinPartVertexDenominator.denominator_lower p
    (ThinPartVertexSmallDisk.argument_bound _ hz) (ThinPartVertexSmallDisk.argument_bound _ hs)
  have hr := pairedRoot_bound p hp (1/10) (by norm_num) le_rfl hz hs
  have hm := mul_le_mul_of_nonneg_left hr (abs_nonneg ThinPartVertexChartConstants.cB)
  nlinarith [coefficient_bound]

/-- Literal positive-coefficient polynomial in the exact g-108 numerator. -/
def differencePolynomial (w : ℂ) : ℂ :=
  w^24+42*w^20+590*w^16+2832*w^12+585*w^8+46*w^4

theorem g_difference (w : ℂ) (ha : A w≠0) :
    g w-108= -108*differencePolynomial w/A w^3 := by
  unfold g ThinPartVertexDensityFactor.E differencePolynomial
  field_simp [ha]
  unfold A
  ring

theorem difference_bound (w : ℂ) (hw : ‖w‖≤1/10) : ‖differencePolynomial w‖≤1/200 := by
  have h4 := pow_le_pow_left₀ (norm_nonneg w) hw 4
  have h8 := pow_le_pow_left₀ (norm_nonneg w) hw 8
  have h12 := pow_le_pow_left₀ (norm_nonneg w) hw 12
  have h16 := pow_le_pow_left₀ (norm_nonneg w) hw 16
  have h20 := pow_le_pow_left₀ (norm_nonneg w) hw 20
  have h24 := pow_le_pow_left₀ (norm_nonneg w) hw 24
  have h1 := norm_add_le (w^24) (42*w^20)
  have h2 := norm_add_le (w^24+42*w^20) (590*w^16)
  have h3 := norm_add_le (w^24+42*w^20+590*w^16) (2832*w^12)
  have h4a := norm_add_le (w^24+42*w^20+590*w^16+2832*w^12) (585*w^8)
  have h5 := norm_add_le (w^24+42*w^20+590*w^16+2832*w^12+585*w^8) (46*w^4)
  norm_num only [norm_mul,norm_pow,Complex.norm_ofNat] at h1 h2 h3 h4a h5
  norm_num at h4 h8 h12 h16 h20 h24
  unfold differencePolynomial
  linarith

theorem g_close (w : ℂ) (hw : ‖w‖≤1/10) : ‖g w-108‖≤1 := by
  have ha := (ThinPartVertexSmallDisk.exclusions _ hw).1
  have hb := ThinPartVertexSmallDisk.A_bound w hw
  have hp := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤9/10) hb 3
  rw [g_difference w ha,norm_div,norm_mul,norm_pow]
  norm_num
  apply (div_le_iff₀ (by positivity : 0<‖A w‖^3)).2
  nlinarith [difference_bound w hw]

/-- Both rational factors stay near108 independently; no conjugation is used. -/
theorem gg_close (p : CP) (hz : ‖z p‖≤1/10) (hs : ‖zs p‖≤1/10) :
    ‖gg p-11664‖≤364 := by
  have he : gg p-11664=g (z p)*(g (zs p)-108)+108*(g (z p)-108) := by unfold gg;ring
  rw [he]
  have ht := norm_add_le (g (z p)*(g (zs p)-108)) (108*(g (z p)-108))
  simp only [norm_mul,Complex.norm_ofNat] at ht
  have hm := mul_le_mul (ThinPartVertexSmallDisk.g_bound _ hz) (g_close _ hs)
    (norm_nonneg _) (by norm_num : (0:ℝ)≤256)
  nlinarith [g_close _ hz]

theorem gg_slit (p : CP) (hz : ‖z p‖≤1/10) (hs : ‖zs p‖≤1/10) : gg p∈slitPlane := by
  have hre := Complex.re_le_norm ((11664:ℂ)-gg p)
  rw [norm_sub_rev] at hre
  norm_num at hre
  apply mem_slitPlane_iff.mpr
  exact Or.inl (by linarith [gg_close p hz hs])

theorem cutProduct_close (p : CP) (hz : ‖z p‖≤1/10) (hs : ‖zs p‖≤1/10) :
    ‖cutProduct p-1‖≤9/16 := by
  have hu := ThinPartVertexSmallDisk.argument_bound _ hz
  have hv := ThinPartVertexSmallDisk.argument_bound _ hs
  change ‖zeta p‖≤1/4 at hu
  change ‖zetas p‖≤1/4 at hv
  have he : cutProduct p-1=(-zeta p)+(-zetas p)+zeta p*zetas p := by unfold cutProduct;ring
  rw [he]
  have h1 := norm_add_le (-zeta p) (-zetas p)
  have h2 := norm_add_le (-zeta p+-zetas p) (zeta p*zetas p)
  simp only [norm_neg,norm_mul] at h1 h2
  have hm := mul_le_mul hu hv (norm_nonneg _) (by norm_num : (0:ℝ)≤1/4)
  nlinarith

theorem cutProduct_slit (p : CP) (hz : ‖z p‖≤1/10) (hs : ‖zs p‖≤1/10) :
    cutProduct p∈slitPlane := by
  have hre := Complex.re_le_norm ((1:ℂ)-cutProduct p)
  rw [norm_sub_rev] at hre
  simp only [sub_re,one_re] at hre
  apply mem_slitPlane_iff.mpr
  exact Or.inl (by linarith [cutProduct_close p hz hs])

theorem denominator_ne (p : CP) (hp : p∈ThinPartComplexVertex.safe)
    (hz : ‖z p‖≤1/10) (hs : ‖zs p‖≤1/10) :
    ThinPartVertexDensityFactor.denominator ThinPartVertexChartConstants.cA
      ThinPartVertexChartConstants.cB ThinPartVertexHypergeometric.h ThinPartVertexHypergeometric.H p≠0 :=
  norm_pos_iff.mp ((mul_pos ThinPartVertexChartConstants.cA_pos (by norm_num)).trans
    (denominator_lower p hp hz hs))

theorem density_analytic (p : CP) (hp : p∈ThinPartComplexVertex.safe)
    (hz : ‖z p‖≤1/10) (hs : ‖zs p‖≤1/10) :
    AnalyticAt ℂ ThinPartVertexHypergeometric.density p := by
  have ht : ‖zeta p‖≤1/4 := ThinPartVertexSmallDisk.argument_bound _ hz
  have hts : ‖zetas p‖≤1/4 := ThinPartVertexSmallDisk.argument_bound _ hs
  exact ThinPartVertexHypergeometric.density_analytic p hp
    (ThinPartVertexSmallDisk.exclusions _ hz).1 (ThinPartVertexSmallDisk.exclusions _ hs).1
    (gg_slit p hz hs) (cutProduct_slit p hz hs)
    (by linarith [ht])
    (by linarith [hts]) (denominator_ne p hp hz hs)

theorem density_ne (p : CP) (hp : p∈ThinPartComplexVertex.safe)
    (hz : ‖z p‖≤1/10) (hs : ‖zs p‖≤1/10) : ThinPartVertexHypergeometric.density p≠0 := by
  obtain ⟨ha,hB,h4⟩ := ThinPartVertexSmallDisk.exclusions _ hz
  obtain ⟨has,hBs,hs4⟩ := ThinPartVertexSmallDisk.exclusions _ hs
  exact ThinPartVertexHypergeometric.density_ne p ha has h4 hs4 hB hBs (denominator_ne p hp hz hs)

theorem finite_residual_analytic {ι : Type*} (s : Finset ι) (coef : ι → ℂ)
    (a b : ι → ℕ) (c d : ι → Fin 2) (i j k : Fin 3) (sigma : ℂ) (p : CP)
    (hp : p∈ThinPartComplexVertex.safe) (hz : ‖z p‖≤1/10) (hs : ‖zs p‖≤1/10) :
    AnalyticAt ℂ (ThinPartVertexResidualDensity.residual ThinPartVertexHypergeometric.density sigma
      (ThinPartComplexResidual.finiteTrial s coef a b c d i j k)) p :=
  ThinPartVertexResidualDensity.finite_residual_analytic s coef a b c d i j k _ sigma _ hp
    (density_analytic p hp hz hs) (density_ne p hp hz hs)

/-- A concrete actual complex-coordinate preimage lies in the common density domain. -/
theorem complex_disk_subset :
    {p : CP | p∈ThinPartComplexVertex.safe ∧ ‖z p‖≤1/10 ∧ ‖zs p‖≤1/10} ⊆
      ThinPartVertexEllipseNeighborhood.densityDomain := by
  intro p hp
  exact ⟨hp.1,density_analytic p hp.1 hp.2.1 hp.2.2,density_ne p hp.1 hp.2.1 hp.2.2⟩

/-- Actual nonreal source with equal independent partners, not conjugate partners. -/
theorem model_admission :
    let p : CP := (I/100,0)
    p∈ThinPartComplexVertex.safe ∧ ‖z p‖≤1/10 ∧ ‖zs p‖≤1/10 := by
  dsimp only
  let p : CP := (I/100,0)
  have hp : p∈ThinPartComplexVertex.safe := by norm_num [p,ThinPartComplexVertex.safe]
  have hh : ThinPartComplexVertex.height p=(Real.sqrt (9999/10000):ℂ) := by
    unfold ThinPartComplexVertex.height
    have he : ThinPartComplexVertex.radicand p=((9999/10000:ℝ):ℂ) := by
      norm_num [p,ThinPartComplexVertex.radicand,div_pow,Complex.I_sq]
    rw [he,ThinPartComplexVertex.root_ofReal _ (by norm_num)]
  have hd : ‖(Real.sqrt (9999/10000):ℂ)+1‖=Real.sqrt (9999/10000)+1 := by
    rw [←Complex.ofReal_one,←Complex.ofReal_add,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (by positivity)]
  have hb : (1/100:ℝ)/(Real.sqrt (9999/10000)+1)≤1/10 := by
    apply (div_le_iff₀ (by positivity)).2
    nlinarith [Real.sqrt_nonneg (9999/10000)]
  have hzval : z p=(I/100)/((Real.sqrt (9999/10000):ℂ)+1) := by
    change (I/100)/(ThinPartComplexVertex.height p+1)+
      I*((I/100)*tan 0/(ThinPartComplexVertex.height p+1))=_
    rw [hh]
    simp
  have hsval : zs p=(I/100)/((Real.sqrt (9999/10000):ℂ)+1) := by
    change (I/100)/(ThinPartComplexVertex.height p+1)-
      I*((I/100)*tan 0/(ThinPartComplexVertex.height p+1))=_
    rw [hh]
    simp
  refine ⟨hp,?_,?_⟩
  · rw [hzval]
    simpa only [norm_div,norm_I,Complex.norm_ofNat,hd] using hb
  · rw [hsval]
    simpa only [norm_div,norm_I,Complex.norm_ofNat,hd] using hb

theorem nonreal_model :
    let p : CP := (I/100,0)
    0<p.1.im ∧ AnalyticAt ℂ ThinPartVertexHypergeometric.density p ∧
      ThinPartVertexHypergeometric.density p≠0 := by
  dsimp only
  obtain ⟨hp,hz,hs⟩ := model_admission
  exact ⟨by norm_num,density_analytic _ hp hz hs,density_ne _ hp hz hs⟩

end Bolza.ThinPartVertexComplexDisk
