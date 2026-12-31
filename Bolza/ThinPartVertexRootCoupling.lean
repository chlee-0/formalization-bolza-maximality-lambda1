/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartVertexGaussEndpoint

/-! Actual signed radial coupling for the literal paired root.
Real conjugacy is used only on the real source slice. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
namespace Bolza.ThinPartVertexRootCoupling
open Set Complex
open ThinPartVertexDensityFactor (z g zeta pairedRoot)
open ThinPartVertexRealDensity (realR realPower realDenominator)
open ThinPartComplexVertex (ofReal)

/-- The exp-log eighth power of x² has actual fourth power x for x>0. -/
theorem realPower_fourth (x : ℝ) (hx : 0<x) : realPower (x^2) (1/8)^4=x := by
  unfold realPower
  rw [←Real.exp_natCast_mul,Real.log_pow]
  convert Real.exp_log hx using 1 <;> congr 1 <;> ring

/-- This uses the actual signed source radius, not independent arguments. -/
theorem zeta_norm (p : ThinPartFermi.Plane) (hc : Real.cos p.2≠0) :
    ‖zeta (ofReal p)‖=|realR p|^4*‖g (z (ofReal p))‖ := by
  rw [ThinPartVertexDensityFactor.zeta,norm_mul,norm_pow,
    ThinPartVertexSmallDisk.source_norm p hc]

/-- The signed real root has exact fourth power norm(zeta), including R=0. -/
theorem signedRoot_fourth (p : ThinPartFermi.Plane) (hc : Real.cos p.2≠0)
    (hg : g (z (ofReal p))≠0) :
    (realR p*realPower (‖g (z (ofReal p))‖^2) (1/8))^4=‖zeta (ofReal p)‖ := by
  rw [mul_pow,realPower_fourth _ (norm_pos_iff.mpr hg),zeta_norm p hc]
  rw [←abs_pow,abs_of_nonneg (by positivity : (0:ℝ)≤realR p^4)]

/-- Norm version for the actual complex paired-root expression. -/
theorem pairedRoot_fourth (p : ThinPartFermi.Plane) (hc : Real.cos p.2≠0)
    (hg : g (z (ofReal p))≠0) :
    ‖pairedRoot (ofReal p)‖^4=‖zeta (ofReal p)‖ := by
  rw [ThinPartVertexRealDensity.pairedRoot_ofReal,Complex.norm_real,Real.norm_eq_abs]
  rw [←abs_pow,abs_of_nonneg (by positivity)]
  exact signedRoot_fourth p hc hg

/-- The totalized exponential-log factor is positive; the sign is exactly R's. -/
theorem signedRoot_pos_iff (p : ThinPartFermi.Plane) :
    0<realR p*realPower (‖g (z (ofReal p))‖^2) (1/8) ↔ 0<realR p := by
  exact mul_pos_iff_of_pos_right (ThinPartVertexRealDensity.realPower_pos _ _)

theorem signedRoot_nonpos_iff (p : ThinPartFermi.Plane) :
    realR p*realPower (‖g (z (ofReal p))‖^2) (1/8)≤0 ↔ realR p≤0 := by
  simpa only [not_lt] using not_congr (signedRoot_pos_iff p)

theorem pairedRoot_zero_iff (p : ThinPartFermi.Plane) :
    pairedRoot (ofReal p)=0 ↔ realR p=0 := by
  rw [ThinPartVertexRealDensity.pairedRoot_ofReal,Complex.ofReal_eq_zero,
    mul_eq_zero]
  simp only [(ThinPartVertexRealDensity.realPower_pos _ _).ne',or_false]

/-- No supplied root allowance is needed on the actual closed unit-argument region. -/
theorem pairedRoot_norm_le (p : ThinPartFermi.Plane) (hc : Real.cos p.2≠0)
    (hg : g (z (ofReal p))≠0) (ht : ‖zeta (ofReal p)‖≤1) :
    ‖pairedRoot (ofReal p)‖≤1 := by
  have hp := pairedRoot_fourth p hc hg
  by_contra h
  have h1 : 1<‖pairedRoot (ofReal p)‖ := lt_of_not_ge h
  have h2 : 1<‖pairedRoot (ofReal p)‖^2 := by nlinarith
  have h4 : 1<‖pairedRoot (ofReal p)‖^4 := by nlinarith [sq_nonneg (‖pairedRoot (ofReal p)‖^2-1)]
  linarith

theorem signedRoot_abs_le (p : ThinPartFermi.Plane) (hc : Real.cos p.2≠0)
    (hg : g (z (ofReal p))≠0) (ht : ‖zeta (ofReal p)‖≤1) :
    |realR p*realPower (‖g (z (ofReal p))‖^2) (1/8)|≤1 := by
  simpa only [ThinPartVertexRealDensity.pairedRoot_ofReal,Complex.norm_real,Real.norm_eq_abs]
    using pairedRoot_norm_le p hc hg ht

/-- In the negative signed source half the actual second denominator term helps. -/
theorem negative_denominator_lower (p : ThinPartFermi.Plane)
    (hr : realR p≤0) (ht : ‖zeta (ofReal p)‖≤1) :
    ThinPartVertexChartConstants.cA*(487/504)^2≤realDenominator p := by
  have hn := (ThinPartVertexCoefficientTail.h_norm_bounds _ ht).1
  have hp := ThinPartVertexChartConstants.cA_pos
  have hs : 0≤ThinPartVertexChartConstants.cB*
      (realR p*realPower (‖g (z (ofReal p))‖^2) (1/8)) :=
    mul_nonneg_of_nonpos_of_nonpos ThinPartVertexChartConstants.cB_neg.le
      ((signedRoot_nonpos_iff p).2 hr)
  unfold realDenominator
  have hm := mul_nonneg hs (sq_nonneg ‖ThinPartVertexHypergeometric.H (zeta (ofReal p))‖)
  have hb : (487/504:ℝ)^2≤‖ThinPartVertexHypergeometric.h (zeta (ofReal p))‖^2 := by
    nlinarith [norm_nonneg (ThinPartVertexHypergeometric.h (zeta (ofReal p)))]
  have hh := mul_le_mul_of_nonneg_left hb hp.le
  nlinarith only [hh,hm]

/-- Strict positivity on this actual half-region does not assume a denominator law. -/
theorem negative_denominator_pos (p : ThinPartFermi.Plane)
    (hr : realR p≤0) (ht : ‖zeta (ofReal p)‖≤1) : 0<realDenominator p :=
  (mul_pos ThinPartVertexChartConstants.cA_pos (by norm_num)).trans_le
    (negative_denominator_lower p hr ht)

/-- Strict argument admission gives a strict actual root bound. -/
theorem pairedRoot_norm_lt (p : ThinPartFermi.Plane) (hc : Real.cos p.2≠0)
    (hg : g (z (ofReal p))≠0) (ht : ‖zeta (ofReal p)‖<1) :
    ‖pairedRoot (ofReal p)‖<1 := by
  have hp := pairedRoot_fourth p hc hg
  have hn := pairedRoot_norm_le p hc hg ht.le
  by_contra h
  have he : ‖pairedRoot (ofReal p)‖=1 := le_antisymm hn (le_of_not_gt h)
  rw [he] at hp
  norm_num at hp
  linarith

/-- One-sided actual polynomial exclusions discharge the g nonzero input. -/
theorem pairedRoot_unit_of_geometry (p : ThinPartFermi.Plane) (hc : Real.cos p.2≠0)
    (ha : ThinPartVertexDensityFactor.A (z (ofReal p))≠0) (hz : z (ofReal p)^4≠1)
    (ht : ‖zeta (ofReal p)‖≤1) : ‖pairedRoot (ofReal p)‖≤1 :=
  pairedRoot_norm_le p hc (ThinPartVertexDensityFactor.g_ne _ ha hz) ht

theorem negative_denominator_ne (p : ThinPartFermi.Plane)
    (hr : realR p≤0) (ht : ‖zeta (ofReal p)‖≤1) :
    ThinPartVertexDensityFactor.denominator ThinPartVertexChartConstants.cA
      ThinPartVertexChartConstants.cB ThinPartVertexHypergeometric.h
      ThinPartVertexHypergeometric.H (ofReal p)≠0 := by
  rw [ThinPartVertexRealDensity.denominator_ofReal]
  exact Complex.ofReal_ne_zero.mpr (negative_denominator_pos p hr ht).ne'

/-- No root budget or denominator exclusion is supplied on the negative half-region. -/
theorem negative_density_pos (p : ThinPartFermi.Plane)
    (ha : ThinPartVertexDensityFactor.A (z (ofReal p))≠0) (hz : z (ofReal p)^4≠1)
    (hB : ThinPartVertexDensityFactor.B (z (ofReal p))≠0)
    (hr : realR p≤0) (ht : ‖zeta (ofReal p)‖≤1) :
    0<(ThinPartVertexHypergeometric.density (ofReal p)).re :=
  ThinPartVertexRealDensity.density_re_pos p ha hz hB (negative_denominator_ne p hr ht)

theorem negative_residual_analytic {ι : Type*} (s : Finset ι) (coef : ι → ℂ)
    (a b : ι → ℕ) (c d : ι → Fin 2) (i j k : Fin 3) (sigma : ℂ) (p : ThinPartFermi.Plane)
    (hc : Real.cos p.2≠0)
    (ha : ThinPartVertexDensityFactor.A (z (ofReal p))≠0) (hz : z (ofReal p)^4≠1)
    (hB : ThinPartVertexDensityFactor.B (z (ofReal p))≠0)
    (hr : realR p≤0) (ht : ‖zeta (ofReal p)‖<1) :
    AnalyticAt ℂ (ThinPartVertexResidualDensity.residual ThinPartVertexHypergeometric.density sigma
      (ThinPartComplexResidual.finiteTrial s coef a b c d i j k)) (ofReal p) :=
  ThinPartVertexRealDensity.finite_real_residual_analytic s coef a b c d i j k sigma p hc ha hz hB ht
    (negative_denominator_ne p hr ht.le)

/-- An actual nonvertex source point has a nonzero root strictly inside the unit bound. -/
theorem nonvertex_model :
    let p := ofReal (ThinPartVertexSmallDisk.diskRadius/2,0)
    0<‖pairedRoot p‖ ∧ ‖pairedRoot p‖<1 ∧
      ‖pairedRoot p‖^4=‖zeta p‖ := by
  dsimp only
  let p : ThinPartFermi.Plane := (ThinPartVertexSmallDisk.diskRadius/2,0)
  have hc : Real.cos p.2≠0 := by dsimp [p];norm_num
  have hs : |p.1|≤ThinPartVertexSmallDisk.diskRadius := by
    dsimp [p];rw [abs_of_pos (by linarith [ThinPartVertexSmallDisk.diskRadius_pos])]
    linarith [ThinPartVertexSmallDisk.diskRadius_pos]
  have hi := ThinPartVertexSmallDisk.rectangle_inclusion p hs ⟨le_rfl,by positivity⟩
  obtain ⟨ha,hB,hz,ht,hbudget⟩ := ThinPartVertexSmallDisk.disk_conditions p hc hi.2
  have hg := ThinPartVertexDensityFactor.g_ne _ ha hz
  have hzt : 0<‖zeta (ofReal p)‖ := norm_pos_iff.mpr
    (mul_ne_zero (pow_ne_zero _ ThinPartVertexSmallDisk.nonvertex_model.1) hg)
  have hfour := pairedRoot_fourth p hc hg
  refine ⟨?_,pairedRoot_norm_lt p hc hg (by linarith),hfour⟩
  apply norm_pos_iff.mpr
  intro he
  rw [he,norm_zero,zero_pow (by norm_num)] at hfour
  linarith

/-- A genuinely negative actual source point instantiates the budget-free branch. -/
theorem negative_model :
    let p : ThinPartFermi.Plane := (-ThinPartVertexSmallDisk.diskRadius/2,0)
    realR p<0 ∧ z (ofReal p)≠0 ∧ 0<realDenominator p ∧
      0<(ThinPartVertexHypergeometric.density (ofReal p)).re := by
  dsimp only
  let p : ThinPartFermi.Plane := (-ThinPartVertexSmallDisk.diskRadius/2,0)
  have hr : realR p<0 := by
    unfold realR
    dsimp only [p,Prod.fst,Prod.snd]
    rw [Real.cos_zero,div_one]
    exact div_neg_of_neg_of_pos (by linarith [ThinPartVertexSmallDisk.diskRadius_pos])
      (by linarith [ThinPartGnomonicJacobian.H_pos (ThinPartGnomonicJacobian.polarPlane p)])
  have hc : Real.cos p.2≠0 := by dsimp [p];norm_num
  have hs : |p.1|≤ThinPartVertexSmallDisk.diskRadius := by
    dsimp [p];rw [abs_of_neg (by linarith [ThinPartVertexSmallDisk.diskRadius_pos])]
    linarith [ThinPartVertexSmallDisk.diskRadius_pos]
  have hi := ThinPartVertexSmallDisk.rectangle_inclusion p hs ⟨le_rfl,by positivity⟩
  obtain ⟨ha,hB,hz,ht,hbudget⟩ := ThinPartVertexSmallDisk.disk_conditions p hc hi.2
  have ht1 : ‖zeta (ofReal p)‖≤1 := by linarith
  refine ⟨hr,?_,negative_denominator_pos p hr.le ht1,negative_density_pos p ha hz hB hr.le ht1⟩
  apply norm_pos_iff.mp
  rw [ThinPartVertexSmallDisk.source_norm p hc]
  exact abs_pos.mpr hr.ne

end Bolza.ThinPartVertexRootCoupling
