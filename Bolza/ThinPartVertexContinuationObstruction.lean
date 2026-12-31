/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartVertexNamedTrial

/-! An actual vertex-cell point outside both local series disks.
This obstructs using the raw ordinary series as a global continuation. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
namespace Bolza.ThinPartVertexContinuationObstruction
open Set Complex Topology Filter
open ThinPartVertexDensityFactor (z zs zeta zetas A B)
local notation "CP" => ℂ × ℂ
local notation "Plane" => ThinPartFermi.Plane

/-- The frozen binary radial edges and last angular lower edge, with true pi/4 upper edge. -/
def sourceCell : Set Plane :=
  Icc (5404319552844595/18014398509481984:ℝ) (5404319552844595/9007199254740992:ℝ) ×ˢ
    Icc (2652839157010665/4503599627370496:ℝ) (Real.pi/4)

def point : CP := ThinPartComplexVertex.ofReal (4/7,Real.pi/4)

theorem source_position : ((4/7,Real.pi/4):Plane)∈sourceCell := by
  constructor
  · norm_num
  · constructor
    · linarith [Real.pi_gt_three]
    · rfl

theorem cosine_ne : Real.cos (Real.pi/4)≠0 := by
  apply ne_of_gt
  apply Real.cos_pos_of_mem_Ioo
  constructor <;> linarith [Real.pi_pos]

theorem point_safe : point∈ThinPartComplexVertex.safe :=
  ThinPartComplexVertex.ofReal_safe (4/7,Real.pi/4) cosine_ne

theorem height_value : ThinPartComplexVertex.height point=(9/7:ℂ) := by
  have h81 : Real.sqrt (81:ℝ)=9 := by
    convert Real.sqrt_sq (by norm_num : (0:ℝ)≤9) using 1 <;> norm_num
  have h49 : Real.sqrt (49:ℝ)=7 := by
    convert Real.sqrt_sq (by norm_num : (0:ℝ)≤7) using 1 <;> norm_num
  rw [point,ThinPartComplexVertex.height_ofReal]
  norm_num [ThinPartGnomonicJacobian.H,ThinPartGnomonicJacobian.polarPlane,
    Real.tan_pi_div_four,Real.sqrt_div,h81,h49]

theorem partner_values : z point=(1+I)/4 ∧ zs point=(1-I)/4 := by
  have ht : tan point.2=1 := by
    change tan ((Real.pi/4:ℝ):ℂ)=1
    rw [←Complex.ofReal_tan,Real.tan_pi_div_four,Complex.ofReal_one]
  unfold z zs ThinPartComplexVertex.project
  rw [height_value,ht]
  norm_num [point,ThinPartComplexVertex.ofReal]
  constructor <;> ring

theorem partner_fourths : z point^4=(-1/64:ℂ) ∧ zs point^4=(-1/64:ℂ) := by
  rw [partner_values.1,partner_values.2]
  norm_num [pow_succ,Complex.ext_iff,Complex.div_re,Complex.div_im,
    Complex.normSq_apply,Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,
    Complex.sub_re,Complex.sub_im]

theorem argument_values :
    zeta point=(-4569760000/1214767763:ℂ) ∧
    zetas point=(-4569760000/1214767763:ℂ) := by
  have hz8 : z point^8=(z point^4)^2 := by ring
  have hs8 : zs point^8=(zs point^4)^2 := by ring
  simp only [zeta,zetas,ThinPartVertexDensityFactor.g,ThinPartVertexDensityFactor.E,A,
    hz8,hs8,partner_fourths.1,partner_fourths.2]
  norm_num

theorem arguments_outside : 3<‖zeta point‖ ∧ 3<‖zetas point‖ := by
  rw [argument_values.1,argument_values.2]
  norm_num [norm_div]

/-- The source is geometrically nondegenerate; the failed input is the local series gate. -/
theorem rational_guards :
    A (z point)≠0 ∧ A (zs point)≠0 ∧ B (z point)≠0 ∧ B (zs point)≠0 ∧
      z point^4≠1 ∧ zs point^4≠1 := by
  have hz8 : z point^8=(z point^4)^2 := by ring
  have hs8 : zs point^8=(zs point^4)^2 := by ring
  have hz12 : z point^12=(z point^4)^3 := by ring
  have hs12 : zs point^12=(zs point^4)^3 := by ring
  norm_num [A,B,hz8,hs8,hz12,hs12,partner_fourths.1,partner_fourths.2]

theorem product_cuts :
    ThinPartVertexDensityFactor.gg point∈slitPlane ∧
    ThinPartVertexDensityFactor.cutProduct point∈slitPlane := by
  have hz : ThinPartVertexDensityFactor.g (z point)=(292464640000/1214767763:ℂ) := by
    have h := argument_values.1
    rw [zeta,partner_fourths.1] at h
    linear_combination -64*h
  have hs : ThinPartVertexDensityFactor.g (zs point)=(292464640000/1214767763:ℂ) := by
    have h := argument_values.2
    rw [zetas,partner_fourths.2] at h
    linear_combination -64*h
  constructor
  · apply mem_slitPlane_iff.mpr
    left
    norm_num [ThinPartVertexDensityFactor.gg,hz,hs]
  · apply mem_slitPlane_iff.mpr
    left
    norm_num [ThinPartVertexDensityFactor.cutProduct,argument_values.1,argument_values.2]

/-- Finite local radius plus the term test forces the totalized scalar sum to zero outside it. -/
theorem ordinary_zero_outside (alpha beta gamma w : ℂ)
    (hr : (ordinaryHypergeometricSeries ℂ alpha beta gamma).radius=1) (hw : 1<‖w‖) :
    ordinaryHypergeometric alpha beta gamma w=0 := by
  rw [ordinaryHypergeometric_eq_tsum]
  apply tsum_eq_zero_of_not_summable
  intro hs
  have ht := tendsto_norm.comp hs.tendsto_atTop_zero
  have he : Tendsto (fun n => ‖ordinaryHypergeometricSeries ℂ alpha beta gamma n‖ *
      (‖w‖₊:ℝ)^n) atTop (𝓝 (0:ℝ)) := by
    simpa [ordinaryHypergeometricSeries,FormalMultilinearSeries.ofScalars_norm,
      ordinaryHypergeometricCoefficient,Function.comp_def,norm_smul,norm_pow] using ht
  have hl := (ordinaryHypergeometricSeries ℂ alpha beta gamma).le_radius_of_tendsto he
  rw [hr] at hl
  have hw' : (1:ENNReal)<(‖w‖₊:ENNReal) := by exact_mod_cast hw
  exact (not_le_of_gt hw') hl

theorem components_zero_of_outside (p : CP) (hz : 1<‖zeta p‖) (hs : 1<‖zetas p‖) :
    ThinPartVertexHypergeometric.h (zeta p)=0 ∧
    ThinPartVertexHypergeometric.h (zetas p)=0 ∧
    ThinPartVertexHypergeometric.H (zeta p)=0 ∧
    ThinPartVertexHypergeometric.H (zetas p)=0 := by
  have hh : (ordinaryHypergeometricSeries ℂ (ThinPartVertexChartConstants.a:ℂ)
      (ThinPartVertexChartConstants.b:ℂ) (ThinPartVertexChartConstants.c:ℂ)).radius=1 :=
    ThinPartVertexHypergeometric.h_radius
  have hH := ThinPartVertexHypergeometric.H_radius
  exact ⟨ordinary_zero_outside _ _ _ _ hh hz,ordinary_zero_outside _ _ _ _ hh hs,
    ordinary_zero_outside _ _ _ _ hH hz,ordinary_zero_outside _ _ _ _ hH hs⟩

theorem raw_components_zero :
    ThinPartVertexHypergeometric.h (zeta point)=0 ∧
    ThinPartVertexHypergeometric.h (zetas point)=0 ∧
    ThinPartVertexHypergeometric.H (zeta point)=0 ∧
    ThinPartVertexHypergeometric.H (zetas point)=0 :=
  components_zero_of_outside point (by linarith [arguments_outside.1]) (by linarith [arguments_outside.2])

theorem density_zero_of_outside (p : CP) (hz : 1<‖zeta p‖) (hs : 1<‖zetas p‖) :
    ThinPartVertexHypergeometric.density p=0 := by
  have h := components_zero_of_outside p hz hs
  simp [ThinPartVertexHypergeometric.density,ThinPartVertexChartConstants.density,
    ThinPartVertexDensityFactor.density,ThinPartVertexDensityFactor.denominator,
    h.1,h.2.1,h.2.2.1,h.2.2.2]

theorem raw_denominator_zero :
    ThinPartVertexDensityFactor.denominator ThinPartVertexChartConstants.cA
      ThinPartVertexChartConstants.cB ThinPartVertexHypergeometric.h
      ThinPartVertexHypergeometric.H point=0 := by
  simp [ThinPartVertexDensityFactor.denominator,raw_components_zero.1,
    raw_components_zero.2.1,raw_components_zero.2.2.1,raw_components_zero.2.2.2]

theorem raw_density_zero : ThinPartVertexHypergeometric.density point=0 := by
  simp [ThinPartVertexHypergeometric.density,ThinPartVertexChartConstants.density,
    ThinPartVertexDensityFactor.density,raw_denominator_zero]

/-- Totalized division makes every raw residual zero here; this is not a certified small physical residual. -/
theorem raw_residual_zero (sigma : ℂ) (F : ((Fin 3 → ℂ) × (Fin 3 → ℂ)) → ℂ) :
    ThinPartVertexResidualDensity.residual ThinPartVertexHypergeometric.density sigma F point=0 := by
  simp [ThinPartVertexResidualDensity.residual,raw_density_zero]

/-- The totalized zero persists on a complex neighborhood; it is not confined to an endpoint. -/
theorem eventually_raw_zero : ∀ᶠ p in 𝓝 point,ThinPartVertexHypergeometric.density p=0 := by
  have ha := ThinPartVertexDensityFactor.argument_analytic point point_safe
    rational_guards.1 rational_guards.2.1
  have hz := (ha.2.1.continuousAt.norm).eventually
    (Ioi_mem_nhds (by linarith [arguments_outside.1] : 1<‖zeta point‖))
  have hs := (ha.2.2.1.continuousAt.norm).eventually
    (Ioi_mem_nhds (by linarith [arguments_outside.2] : 1<‖zetas point‖))
  filter_upwards [hz,hs] with p hp hps
  exact density_zero_of_outside p hp hps

/-- A strictly interior real cell point also has the totalized zero density. -/
theorem interior_zero_model : ∃ q : Plane,
    (5404319552844595/18014398509481984:ℝ)<q.1 ∧
    q.1<(5404319552844595/9007199254740992:ℝ) ∧
    (2652839157010665/4503599627370496:ℝ)<q.2 ∧ q.2<Real.pi/4 ∧
    ThinPartVertexHypergeometric.density (ThinPartComplexVertex.ofReal q)=0 := by
  have hc : ContinuousAt (fun t : ℝ => ThinPartComplexVertex.ofReal (4/7,t)) (Real.pi/4) := by
    unfold ThinPartComplexVertex.ofReal
    fun_prop
  have he := hc.eventually eventually_raw_zero
  obtain ⟨l,u,hl,hu⟩ := he.exists_Ioo_subset
  have hb : max l (2652839157010665/4503599627370496:ℝ)<Real.pi/4 := by
    apply max_lt hl.1
    linarith [Real.pi_gt_three]
  obtain ⟨t,htl,htu⟩ := exists_between hb
  refine ⟨(4/7,t),by norm_num,by norm_num,?_,htu,?_⟩
  · exact lt_of_le_of_lt (le_max_right _ _) htl
  · apply hu
    exact ⟨lt_of_le_of_lt (le_max_left _ _) htl,htu.trans hl.2⟩

theorem no_closed_unit_admission :
    ¬∀ p∈sourceCell,‖zeta (ThinPartComplexVertex.ofReal p)‖≤1 := by
  intro h
  have ht := h (4/7,Real.pi/4) source_position
  change ‖zeta point‖≤1 at ht
  linarith [arguments_outside.1]

theorem no_positive_raw_density :
    ¬∀ p∈sourceCell,0<‖ThinPartVertexHypergeometric.density (ThinPartComplexVertex.ofReal p)‖ := by
  intro h
  have ht := h (4/7,Real.pi/4) source_position
  change 0<‖ThinPartVertexHypergeometric.density point‖ at ht
  rw [raw_density_zero,norm_zero] at ht
  exact (lt_irrefl 0) ht

end Bolza.ThinPartVertexContinuationObstruction
