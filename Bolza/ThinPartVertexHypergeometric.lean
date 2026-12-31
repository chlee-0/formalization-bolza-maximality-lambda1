/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartVertexChartConstants
public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric

/-! Actual local hypergeometric series in the vertex density.
The functions below are used only inside their unit disk of convergence.
No global cut-plane continuation or machine evaluation is identified here. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace Bolza.ThinPartVertexHypergeometric
open Set Topology Filter
open scoped ContDiff
open ThinPartVertexChartConstants (a b c c2)
local notation "CP" => ℂ × ℂ
local notation "CW" => (Fin 3 → ℂ) × (Fin 3 → ℂ)

def h : ℂ → ℂ := ordinaryHypergeometric (a:ℂ) (b:ℂ) (c:ℂ)
def H : ℂ → ℂ := ordinaryHypergeometric ((c2-a:ℝ):ℂ) ((c2-b:ℝ):ℂ) ((c2-a-b+1:ℝ):ℂ)
def hSeries : FormalMultilinearSeries ℂ ℂ ℂ := ordinaryHypergeometricSeries ℂ (a:ℂ) (b:ℂ) (c:ℂ)
def HSeries : FormalMultilinearSeries ℂ ℂ ℂ :=
  ordinaryHypergeometricSeries ℂ ((c2-a:ℝ):ℂ) ((c2-b:ℝ):ℂ) ((c2-a-b+1:ℝ):ℂ)

theorem positive_parameters_radius (alpha beta gamma : ℝ)
    (ha : 0<alpha) (hb : 0<beta) (hc : 0<gamma) :
    (ordinaryHypergeometricSeries ℂ (alpha:ℂ) (beta:ℂ) (gamma:ℂ)).radius=1 := by
  apply ordinaryHypergeometricSeries_radius_eq_one
  intro n
  have hn : 0≤(n:ℝ) := Nat.cast_nonneg n
  refine ⟨?_,?_,?_⟩ <;> intro he
  all_goals
    have hr := congrArg Complex.re he
    simp only [Complex.natCast_re,Complex.neg_re,Complex.ofReal_re] at hr
    linarith

theorem h_radius : hSeries.radius=1 := by
  apply positive_parameters_radius <;> norm_num [a,b,c]

theorem H_radius : HSeries.radius=1 := by
  apply positive_parameters_radius <;> norm_num [a,b,c,c2]

theorem h_powerSeries : HasFPowerSeriesOnBall h hSeries 0 1 := by
  have hr : 0<hSeries.radius := by rw [h_radius];norm_num
  change HasFPowerSeriesOnBall hSeries.sum hSeries 0 1
  simpa only [h_radius] using hSeries.hasFPowerSeriesOnBall hr

theorem H_powerSeries : HasFPowerSeriesOnBall H HSeries 0 1 := by
  have hr : 0<HSeries.radius := by rw [H_radius];norm_num
  change HasFPowerSeriesOnBall HSeries.sum HSeries 0 1
  simpa only [H_radius] using HSeries.hasFPowerSeriesOnBall hr

theorem h_zero : h 0=1 := ordinaryHypergeometric_zero _ _ _
theorem H_zero : H 0=1 := ordinaryHypergeometric_zero _ _ _

theorem h_analytic (z : ℂ) (hz : ‖z‖<1) : AnalyticAt ℂ h z := by
  apply h_powerSeries.analyticOnNhd
  simpa only [← ENNReal.coe_one,Metric.eball_coe,NNReal.coe_one,Metric.mem_ball,dist_zero_right] using hz

theorem H_analytic (z : ℂ) (hz : ‖z‖<1) : AnalyticAt ℂ H z := by
  apply H_powerSeries.analyticOnNhd
  simpa only [← ENNReal.coe_one,Metric.eball_coe,NNReal.coe_one,Metric.mem_ball,dist_zero_right] using hz

/-- Exact nonconstant local coefficient, derived from the actual series. -/
theorem h_derivative_zero : HasDerivAt h (17/2016) 0 := by
  convert h_powerSeries.hasFPowerSeriesAt.hasDerivAt using 1
  norm_num [hSeries,ordinaryHypergeometricSeries,ordinaryHypergeometricCoefficient,a,b,c]

theorem H_derivative_zero : HasDerivAt H (161/2592) 0 := by
  convert H_powerSeries.hasFPowerSeriesAt.hasDerivAt using 1
  norm_num [HSeries,ordinaryHypergeometricSeries,ordinaryHypergeometricCoefficient,a,b,c,c2]

/-- The actual local series, with actual Gamma constants, instantiate the density. -/
def density : CP → ℂ := ThinPartVertexChartConstants.density h H


/-- On the unit argument region, actual component regularity is derived from the
convergent series; the geometric branch/denominator inputs stay explicit. -/
theorem density_analytic (p : CP) (hp : p∈ThinPartComplexVertex.safe)
    (ha : ThinPartVertexDensityFactor.A (ThinPartVertexDensityFactor.z p)≠0)
    (hb : ThinPartVertexDensityFactor.A (ThinPartVertexDensityFactor.zs p)≠0)
    (hg : ThinPartVertexDensityFactor.gg p∈Complex.slitPlane)
    (hc : ThinPartVertexDensityFactor.cutProduct p∈Complex.slitPlane)
    (hz : ‖ThinPartVertexDensityFactor.zeta p‖<1) (hs : ‖ThinPartVertexDensityFactor.zetas p‖<1)
    (hd : ThinPartVertexDensityFactor.denominator ThinPartVertexChartConstants.cA
      ThinPartVertexChartConstants.cB h H p≠0) : AnalyticAt ℂ density p :=
  ThinPartVertexDensityFactor.density_analytic _ _ _ h H p hp ha hb hg hc
    (h_analytic _ hz) (h_analytic _ hs) (H_analytic _ hz) (H_analytic _ hs) hd

theorem density_ne (p : CP)
    (ha : ThinPartVertexDensityFactor.A (ThinPartVertexDensityFactor.z p)≠0)
    (hb : ThinPartVertexDensityFactor.A (ThinPartVertexDensityFactor.zs p)≠0)
    (hz : ThinPartVertexDensityFactor.z p^4≠1) (hs : ThinPartVertexDensityFactor.zs p^4≠1)
    (hB : ThinPartVertexDensityFactor.B (ThinPartVertexDensityFactor.z p)≠0)
    (hBs : ThinPartVertexDensityFactor.B (ThinPartVertexDensityFactor.zs p)≠0)
    (hd : ThinPartVertexDensityFactor.denominator ThinPartVertexChartConstants.cA
      ThinPartVertexChartConstants.cB h H p≠0) : density p≠0 :=
  ThinPartVertexDensityFactor.density_ne _ _ _ h H p
    (Complex.ofReal_ne_zero.mpr ThinPartVertexChartConstants.k3_pos.ne') ha hb hz hs hB hBs hd

theorem finite_residual_analytic {ι : Type*} (s : Finset ι) (coef : ι → ℂ)
    (a b : ι → ℕ) (c d : ι → Fin 2) (i j k : Fin 3) (sigma : ℂ) (p : CP)
    (hp : p∈ThinPartComplexVertex.safe)
    (ha : ThinPartVertexDensityFactor.A (ThinPartVertexDensityFactor.z p)≠0)
    (hb : ThinPartVertexDensityFactor.A (ThinPartVertexDensityFactor.zs p)≠0)
    (hz : ThinPartVertexDensityFactor.z p^4≠1) (hs : ThinPartVertexDensityFactor.zs p^4≠1)
    (hB : ThinPartVertexDensityFactor.B (ThinPartVertexDensityFactor.z p)≠0)
    (hBs : ThinPartVertexDensityFactor.B (ThinPartVertexDensityFactor.zs p)≠0)
    (hg : ThinPartVertexDensityFactor.gg p∈Complex.slitPlane)
    (hc : ThinPartVertexDensityFactor.cutProduct p∈Complex.slitPlane)
    (hzeta : ‖ThinPartVertexDensityFactor.zeta p‖<1)
    (hzetas : ‖ThinPartVertexDensityFactor.zetas p‖<1)
    (hd : ThinPartVertexDensityFactor.denominator ThinPartVertexChartConstants.cA
      ThinPartVertexChartConstants.cB h H p≠0) :
    AnalyticAt ℂ (ThinPartVertexResidualDensity.residual density sigma
      (ThinPartComplexResidual.finiteTrial s coef a b c d i j k)) p :=
  ThinPartVertexResidualDensity.finite_residual_analytic s coef a b c d i j k _ sigma p hp
    (density_analytic p hp ha hb hg hc hzeta hzetas hd) (density_ne p ha hb hz hs hB hBs hd)

theorem vertex_value (theta : ℝ) : density (ThinPartComplexVertex.ofReal (0,theta))=
    746496*(ThinPartVertexChartConstants.k3:ℂ)^2*
      ThinPartVertexDensityFactor.power 11664 (-7/8)/(ThinPartVertexChartConstants.cA:ℂ)^2 :=
  ThinPartVertexChartConstants.vertex_value h H theta h_zero

theorem vertex_ne (theta : ℝ) : density (ThinPartComplexVertex.ofReal (0,theta))≠0 :=
  ThinPartVertexChartConstants.vertex_ne h H theta h_zero

theorem vertex_analytic (theta : ℝ) (hc : Real.cos theta≠0) :
    AnalyticAt ℂ density (ThinPartComplexVertex.ofReal (0,theta)) :=
  ThinPartVertexChartConstants.vertex_analytic h H theta hc h_zero
    (h_analytic 0 (by norm_num)) (H_analytic 0 (by norm_num))

theorem finite_residual_vertex {ι : Type*} (s : Finset ι) (coef : ι → ℂ)
    (a b : ι → ℕ) (c d : ι → Fin 2) (i j k : Fin 3)
    (sigma : ℂ) (theta : ℝ) (hc : Real.cos theta≠0) :
    AnalyticAt ℂ (ThinPartVertexResidualDensity.residual density sigma
      (ThinPartComplexResidual.finiteTrial s coef a b c d i j k))
      (ThinPartComplexVertex.ofReal (0,theta)) :=
  ThinPartVertexChartConstants.finite_residual_vertex s coef a b c d i j k sigma h H theta hc h_zero
    (h_analytic 0 (by norm_num)) (H_analytic 0 (by norm_num))


/-- A common actual neighborhood, independent of the finite trial. This is a local
existence statement, not a numerical ellipse radius. -/
theorem vertex_neighborhood (theta : ℝ) (hc : Real.cos theta≠0) :
    ∃ r : ℝ,0<r ∧
      Metric.ball (ThinPartComplexVertex.ofReal (0,theta)) r⊆ThinPartComplexVertex.safe ∧
      AnalyticOnNhd ℂ density (Metric.ball (ThinPartComplexVertex.ofReal (0,theta)) r) ∧
      ∀ p∈Metric.ball (ThinPartComplexVertex.ofReal (0,theta)) r,density p≠0 := by
  let p := ThinPartComplexVertex.ofReal ((0,theta) : ThinPartFermi.Plane)
  have ha := vertex_analytic theta hc
  have hn := ha.continuousAt.eventually_ne (vertex_ne theta)
  have hs := ThinPartComplexVertex.safe_open.mem_nhds
    (ThinPartComplexVertex.ofReal_safe (0,theta) hc)
  have hg : {q : CP | q∈ThinPartComplexVertex.safe ∧ AnalyticAt ℂ density q ∧ density q≠0}∈𝓝 p := by
    filter_upwards [hs,ha.eventually_analyticAt,hn] with q hsq haq hnq
    exact ⟨hsq,haq,hnq⟩
  obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp hg
  exact ⟨r,hr,(fun q hq => (hsub hq).1),(fun q hq => (hsub hq).2.1),
    fun q hq => (hsub hq).2.2⟩

theorem finite_residual_neighborhood {ι : Type*} (s : Finset ι) (coef : ι → ℂ)
    (a b : ι → ℕ) (c d : ι → Fin 2) (i j k : Fin 3)
    (sigma : ℂ) (theta : ℝ) (hc : Real.cos theta≠0) :
    ∃ r : ℝ,0<r ∧ AnalyticOnNhd ℂ
      (ThinPartVertexResidualDensity.residual density sigma
        (ThinPartComplexResidual.finiteTrial s coef a b c d i j k))
      (Metric.ball (ThinPartComplexVertex.ofReal (0,theta)) r) := by
  obtain ⟨r,hr,hs,ha,hn⟩ := vertex_neighborhood theta hc
  exact ⟨r,hr,ThinPartVertexResidualDensity.finite_residual_on s coef a b c d i j k _ sigma _ hs ha hn⟩

/-- Exact residual value for the actual density and local hypergeometric components. -/
theorem vertex_residual_value :
    let p := ThinPartComplexVertex.ofReal (0,0)
    ThinPartVertexResidualDensity.residual density 0 (fun w : CW => w.1 2*w.2 2) p=2/density p := by
  dsimp only
  have hr : ThinPartVertexResidualDensity.residual (fun _ => 1) 0
      (fun w : CW => w.1 2*w.2 2) (ThinPartComplexVertex.ofReal (0,0))=2 :=
    ThinPartVertexResidualDensity.vertex_model.2.1
  calc
    _ = ThinPartVertexResidualDensity.residual (fun _ => 1) 0
        (fun w : CW => w.1 2*w.2 2) (ThinPartComplexVertex.ofReal (0,0)) /
        density (ThinPartComplexVertex.ofReal (0,0)) := by
      simp only [ThinPartVertexResidualDensity.residual,zero_mul,add_zero,div_one]
    _ = _ := by rw [hr]

/-- A nonvacuous branch-bearing model with the actual Gamma constants and actual
nonconstant local hypergeometric series, not supplied component functions. -/
theorem vertex_model :
    let p := ThinPartComplexVertex.ofReal (0,0)
    let F := fun w : CW => w.1 2*w.2 2
    (ThinPartComplexVertex.data p).2 2=0 ∧ density p≠0 ∧
      ThinPartVertexResidualDensity.residual density 0 F p=2/density p ∧
      ThinPartVertexResidualDensity.residual density 0 F p≠0 ∧
      AnalyticAt ℂ (ThinPartVertexResidualDensity.residual density 0 F) p := by
  dsimp only
  have hp := ThinPartComplexVertex.ofReal_safe (0,0) (by norm_num)
  have ha := vertex_analytic 0 (by norm_num)
  have hn := vertex_ne 0
  have hF : ContDiff ℂ ω (fun w : CW => w.1 2*w.2 2) :=
    (ThinPartComplexResidual.Pproj 2).contDiff.mul (ThinPartComplexResidual.Qproj 2).contDiff
  refine ⟨(ThinPartComplexVertex.vertex_analytic 0 (by norm_num)).2,hn,vertex_residual_value,?_,
    ThinPartVertexResidualDensity.residual_analytic _ _ _ _ hp ha hn hF.contDiffAt.analyticAt⟩
  rw [vertex_residual_value]
  exact div_ne_zero (by norm_num) hn

end Bolza.ThinPartVertexHypergeometric
