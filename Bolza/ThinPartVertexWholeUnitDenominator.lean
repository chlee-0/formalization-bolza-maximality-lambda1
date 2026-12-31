/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartVertexRootCoupling

/-! Actual normalized negative amplitude and whole real unit-argument denominator.
No numerical Gamma enclosure, free root budget or denominator exclusion is assumed. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
namespace Bolza.ThinPartVertexWholeUnitDenominator
open Set Complex
open ThinPartVertexChartConstants (k1 k2 connectionA connectionB cA cB)
open ThinPartVertexHypergeometric (h H)
local notation "u" => Complex.re (h 1)
local notation "v" => Complex.re (H 1)
local notation "S" => Real.sin (Real.pi/8)

theorem sine_bounds : (1/4:ℝ)<S ∧ S<1/2 := by
  have hl := Real.mul_lt_sin (x:=Real.pi/8) (by linarith [Real.pi_pos])
    (by linarith [Real.pi_pos])
  have he : (2/Real.pi)*(Real.pi/8)=(1/4:ℝ) := by field_simp;ring
  rw [he] at hl
  have hu := ThinPartVertexChartConstants.sine_product_gt
  rw [ThinPartVertexChartConstants.sine_product] at hu
  constructor <;> linarith

theorem endpoint_positive : 0<u ∧ 0<v := by
  exact ⟨by linarith [ThinPartVertexCoefficientTail.endpoint_bounds.2.1],
    by linarith [ThinPartVertexHTail.endpoint_bounds.2.1]⟩

/-- Exact source amplitude; the square of the actual h endpoint is essential. -/
theorem amplitude_identity : (-cB/cA)*v^2=u^2*(1-2*S)/(1+2*S) := by
  have hu := endpoint_positive.1.ne'
  have hv := endpoint_positive.2.ne'
  have hS : S≠0 := by linarith [sine_bounds.1]
  have hk1 : k1= -1/u := by
    apply (eq_div_iff hu).2
    nlinarith [ThinPartVertexGaussEndpoint.h_re_k1]
  have hk2 : k2= -1/connectionA :=
    (eq_div_iff ThinPartVertexChartConstants.connectionA_pos.ne').2
      ThinPartVertexChartConstants.k2_connectionA
  have hA : connectionA=((1+2*S)/(4*S))/u :=
    (eq_div_iff hu).2 ThinPartVertexGaussEndpoint.connectionA_h
  have hB : connectionB=((2*S-1)/(4*S))/v :=
    (eq_div_iff hv).2 ThinPartVertexGaussEndpoint.connectionB_H
  have he : -1/u+((1+2*S)/(4*S))/u≠0 := by
    rw [←hk1,←hA]
    exact ThinPartVertexChartConstants.cA_pos.ne'
  have hplus : 1+S*2≠0 := by linarith [sine_bounds.1]
  have hprod : 1-S^2*4≠0 := by nlinarith [sine_bounds.1,sine_bounds.2]
  unfold cA cB
  rw [hk1,hk2,hA,hB]
  generalize hsine : S=ss at *
  field_simp [hu,hv,hS,he]
  ring_nf
  all_goals field_simp [hplus,hprod]
  all_goals ring

/-- Positive endpoint and exact sine bounds give the required rational amplitude. -/
theorem amplitude_lt : (-cB/cA)*v^2<27/64 := by
  have hu := endpoint_positive.1
  have hq : (1-2*S)/(1+2*S)<(1/3:ℝ) := by
    apply (div_lt_iff₀ (by linarith [sine_bounds.1])).2
    linarith [sine_bounds.1]
  have hs : u^2≤(9/8:ℝ)^2 := by
    have hb := ThinPartVertexCoefficientTail.endpoint_bounds.2.2
    nlinarith
  rw [amplitude_identity]
  calc
    _ = u^2*((1-2*S)/(1+2*S)) := by ring
    _ < u^2*(1/3) := mul_lt_mul_of_pos_left hq (sq_pos_of_pos hu)
    _ ≤ 27/64 := by nlinarith

/-- Positive actual H coefficients bound every closed-unit value by its actual endpoint. -/
theorem H_norm_le_endpoint (w : ℂ) (hw : ‖w‖≤1) : ‖H w‖≤v := by
  have hs : Summable ThinPartVertexHTail.coefficient :=
    ThinPartVertexHTail.coefficient_tail_summable.comp_nat_add
  rw [ThinPartVertexHTail.H_eq_tsum]
  calc
    _ ≤ ∑' n,‖(ThinPartVertexHTail.coefficient n:ℂ)*w^n‖ :=
      norm_tsum_le_tsum_norm (ThinPartVertexHTail.H_norm_summable w hw)
    _ ≤ ∑' n,ThinPartVertexHTail.coefficient n :=
      (ThinPartVertexHTail.H_norm_summable w hw).tsum_le_tsum
        (fun n => ThinPartVertexHTail.term_norm_bound w hw n) hs
    _ = v := by
      rw [ThinPartVertexHTail.endpoint_sum,Complex.ofReal_re,hs.tsum_eq_zero_add,
        ThinPartVertexHTail.coefficient_zero]

theorem amplitude_scaled_lt : (-cB)*v^2<cA*(27/64) := by
  have hm := mul_lt_mul_of_pos_right amplitude_lt ThinPartVertexChartConstants.cA_pos
  have he : (-cB/cA)*v^2*cA=(-cB)*v^2 := by
    field_simp [ThinPartVertexChartConstants.cA_pos.ne']
  rw [he] at hm
  linarith

/-- Actual positive signed radius: the geometric root and normalized amplitude
replace every supplied root budget or denominator law. -/
theorem positive_denominator_lower (p : ThinPartFermi.Plane)
    (hc : Real.cos p.2≠0)
    (hg : ThinPartVertexDensityFactor.g (ThinPartVertexDensityFactor.z (ThinPartComplexVertex.ofReal p))≠0)
    (hr : 0<ThinPartVertexRealDensity.realR p)
    (ht : ‖ThinPartVertexDensityFactor.zeta (ThinPartComplexVertex.ofReal p)‖≤1) :
    cA*(11/32)<ThinPartVertexRealDensity.realDenominator p := by
  let t := ThinPartVertexDensityFactor.zeta (ThinPartComplexVertex.ofReal p)
  let T := ThinPartVertexRealDensity.realR p*
    ThinPartVertexRealDensity.realPower
      (‖ThinPartVertexDensityFactor.g (ThinPartVertexDensityFactor.z (ThinPartComplexVertex.ofReal p))‖^2) (1/8)
  have hT : 0<T := (ThinPartVertexRootCoupling.signedRoot_pos_iff p).2 hr
  have hT1 : T≤1 := (le_abs_self T).trans (ThinPartVertexRootCoupling.signedRoot_abs_le p hc hg ht)
  have hH := H_norm_le_endpoint t ht
  have hHsq : ‖H t‖^2≤v^2 := by nlinarith [norm_nonneg (H t)]
  have hprod : T*‖H t‖^2≤v^2 :=
    (mul_le_mul_of_nonneg_right hT1 (sq_nonneg ‖H t‖)).trans (by simpa using hHsq)
  have hmag := mul_le_mul_of_nonneg_left hprod (neg_pos.mpr ThinPartVertexChartConstants.cB_neg).le
  have hneg : cB*T*‖H t‖^2> -cA*(27/64) := by
    nlinarith [amplitude_scaled_lt]
  have hh := (ThinPartVertexCoefficientTail.h_norm_bounds t ht).1
  have hhsq : (49/64:ℝ)<‖h t‖^2 := by nlinarith [norm_nonneg (h t)]
  have hbase := mul_lt_mul_of_pos_left hhsq ThinPartVertexChartConstants.cA_pos
  change cA*(11/32)<cA*‖h t‖^2+cB*
    ThinPartVertexRealDensity.realR p*ThinPartVertexRealDensity.realPower
      (‖ThinPartVertexDensityFactor.g (ThinPartVertexDensityFactor.z (ThinPartComplexVertex.ofReal p))‖^2) (1/8)*‖H t‖^2
  dsimp only [T] at hneg
  nlinarith only [hbase,hneg]

/-- Full actual signed real unit-argument region, including its boundary. -/
theorem real_denominator_lower (p : ThinPartFermi.Plane)
    (hc : Real.cos p.2≠0)
    (hg : ThinPartVertexDensityFactor.g (ThinPartVertexDensityFactor.z (ThinPartComplexVertex.ofReal p))≠0)
    (ht : ‖ThinPartVertexDensityFactor.zeta (ThinPartComplexVertex.ofReal p)‖≤1) :
    cA*(11/32)<ThinPartVertexRealDensity.realDenominator p := by
  by_cases hr : 0<ThinPartVertexRealDensity.realR p
  · exact positive_denominator_lower p hc hg hr ht
  · have hl := ThinPartVertexRootCoupling.negative_denominator_lower p (le_of_not_gt hr) ht
    nlinarith [ThinPartVertexChartConstants.cA_pos]

theorem denominator_norm_lower (p : ThinPartFermi.Plane)
    (hc : Real.cos p.2≠0)
    (hg : ThinPartVertexDensityFactor.g (ThinPartVertexDensityFactor.z (ThinPartComplexVertex.ofReal p))≠0)
    (ht : ‖ThinPartVertexDensityFactor.zeta (ThinPartComplexVertex.ofReal p)‖≤1) :
    cA*(11/32)<‖ThinPartVertexDensityFactor.denominator cA cB h H (ThinPartComplexVertex.ofReal p)‖ := by
  have hl := real_denominator_lower p hc hg ht
  rw [ThinPartVertexRealDensity.denominator_ofReal,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (by nlinarith [ThinPartVertexChartConstants.cA_pos])]
  exact hl

theorem denominator_ne (p : ThinPartFermi.Plane) (hc : Real.cos p.2≠0)
    (ha : ThinPartVertexDensityFactor.A (ThinPartVertexDensityFactor.z (ThinPartComplexVertex.ofReal p))≠0)
    (hz : ThinPartVertexDensityFactor.z (ThinPartComplexVertex.ofReal p)^4≠1)
    (ht : ‖ThinPartVertexDensityFactor.zeta (ThinPartComplexVertex.ofReal p)‖≤1) :
    ThinPartVertexDensityFactor.denominator cA cB h H (ThinPartComplexVertex.ofReal p)≠0 :=
  norm_pos_iff.mp ((mul_pos ThinPartVertexChartConstants.cA_pos (by norm_num)).trans
    (denominator_norm_lower p hc (ThinPartVertexDensityFactor.g_ne _ ha hz) ht))

/-- Actual whole-unit value positivity; no geometric root budget remains. -/
theorem density_pos (p : ThinPartFermi.Plane) (hc : Real.cos p.2≠0)
    (ha : ThinPartVertexDensityFactor.A (ThinPartVertexDensityFactor.z (ThinPartComplexVertex.ofReal p))≠0)
    (hz : ThinPartVertexDensityFactor.z (ThinPartComplexVertex.ofReal p)^4≠1)
    (hB : ThinPartVertexDensityFactor.B (ThinPartVertexDensityFactor.z (ThinPartComplexVertex.ofReal p))≠0)
    (ht : ‖ThinPartVertexDensityFactor.zeta (ThinPartComplexVertex.ofReal p)‖≤1) :
    0<(ThinPartVertexHypergeometric.density (ThinPartComplexVertex.ofReal p)).re :=
  ThinPartVertexRealDensity.density_re_pos p ha hz hB (denominator_ne p hc ha hz ht)

/-- Analytic endpoints still require strict unit admission despite the closed value bound. -/
theorem finite_residual_analytic {ι : Type*} (s : Finset ι) (coef : ι → ℂ)
    (a b : ι → ℕ) (c d : ι → Fin 2) (i j k : Fin 3) (sigma : ℂ) (p : ThinPartFermi.Plane)
    (hc : Real.cos p.2≠0)
    (ha : ThinPartVertexDensityFactor.A (ThinPartVertexDensityFactor.z (ThinPartComplexVertex.ofReal p))≠0)
    (hz : ThinPartVertexDensityFactor.z (ThinPartComplexVertex.ofReal p)^4≠1)
    (hB : ThinPartVertexDensityFactor.B (ThinPartVertexDensityFactor.z (ThinPartComplexVertex.ofReal p))≠0)
    (ht : ‖ThinPartVertexDensityFactor.zeta (ThinPartComplexVertex.ofReal p)‖<1) :
    AnalyticAt ℂ (ThinPartVertexResidualDensity.residual ThinPartVertexHypergeometric.density sigma
      (ThinPartComplexResidual.finiteTrial s coef a b c d i j k)) (ThinPartComplexVertex.ofReal p) :=
  ThinPartVertexRealDensity.finite_real_residual_analytic s coef a b c d i j k sigma p hc ha hz hB ht
    (denominator_ne p hc ha hz ht.le)

/-- Actual positive nonvertex source realization of the whole-unit margin. -/
theorem nonvertex_model :
    let p : ThinPartFermi.Plane := (ThinPartVertexSmallDisk.diskRadius/2,0)
    ThinPartVertexDensityFactor.z (ThinPartComplexVertex.ofReal p)≠0 ∧
      cA*(11/32)<ThinPartVertexRealDensity.realDenominator p ∧
      0<(ThinPartVertexHypergeometric.density (ThinPartComplexVertex.ofReal p)).re := by
  dsimp only
  let p : ThinPartFermi.Plane := (ThinPartVertexSmallDisk.diskRadius/2,0)
  have hc : Real.cos p.2≠0 := by dsimp [p];norm_num
  have hs : |p.1|≤ThinPartVertexSmallDisk.diskRadius := by
    dsimp [p];rw [abs_of_pos (by linarith [ThinPartVertexSmallDisk.diskRadius_pos])]
    linarith [ThinPartVertexSmallDisk.diskRadius_pos]
  have hi := ThinPartVertexSmallDisk.rectangle_inclusion p hs ⟨le_rfl,by positivity⟩
  obtain ⟨ha,hB,hz,ht,hbudget⟩ := ThinPartVertexSmallDisk.disk_conditions p hc hi.2
  have ht1 : ‖ThinPartVertexDensityFactor.zeta (ThinPartComplexVertex.ofReal p)‖≤1 := by linarith
  exact ⟨ThinPartVertexSmallDisk.nonvertex_model.1,
    real_denominator_lower p hc (ThinPartVertexDensityFactor.g_ne _ ha hz) ht1,
    density_pos p hc ha hz hB ht1⟩

end Bolza.ThinPartVertexWholeUnitDenominator
