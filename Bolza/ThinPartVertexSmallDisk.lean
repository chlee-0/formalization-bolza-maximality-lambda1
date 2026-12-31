/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartVertexDenominator

/-! Conservative explicit local source disks for the actual vertex density.
Chamber/ellipse inclusion and physical metric identification remain separate. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
namespace Bolza.ThinPartVertexSmallDisk
open Set Complex
open ThinPartVertexDensityFactor (A B E g z zs zeta zetas)

/-- The actual octahedral denominator stays close to1 on the closed tenth disk. -/
theorem A_bound (w : ℂ) (hw : ‖w‖≤1/10) : 9/10≤‖A w‖ := by
  have h4 := pow_le_pow_left₀ (norm_nonneg w) hw 4
  have h8 := pow_le_pow_left₀ (norm_nonneg w) hw 8
  have he : ‖A w-1‖≤‖w‖^8+14*‖w‖^4 := by
    calc
      _ = ‖w^8+14*w^4‖ := by congr 1;unfold A;ring
      _ ≤ ‖w^8‖+‖14*w^4‖ := norm_add_le _ _
      _ = _ := by simp [norm_mul,norm_pow]
  have ht := norm_sub_norm_le (1:ℂ) (A w)
  rw [norm_one,norm_sub_rev] at ht
  norm_num at h4 h8
  linarith

theorem B_bound (w : ℂ) (hw : ‖w‖≤1/10) : 9/10≤‖B w‖ := by
  have h4 := pow_le_pow_left₀ (norm_nonneg w) hw 4
  have h8 := pow_le_pow_left₀ (norm_nonneg w) hw 8
  have h12 := pow_le_pow_left₀ (norm_nonneg w) hw 12
  have he : ‖B w-1‖≤‖w‖^12+33*‖w‖^8+33*‖w‖^4 := by
    calc
      _ = ‖(w^12-33*w^8)-33*w^4‖ := by congr 1;unfold B;ring
      _ ≤ ‖w^12-33*w^8‖+‖33*w^4‖ := norm_sub_le _ _
      _ ≤ (‖w^12‖+‖33*w^8‖)+‖33*w^4‖ := by
        have ht := norm_sub_le (w^12) (33*w^8)
        linarith
      _ = _ := by simp [norm_mul,norm_pow]
  have ht := norm_sub_norm_le (1:ℂ) (B w)
  rw [norm_one,norm_sub_rev] at ht
  norm_num at h4 h8 h12
  linarith

theorem exclusions (w : ℂ) (hw : ‖w‖≤1/10) : A w≠0 ∧ B w≠0 ∧ w^4≠1 := by
  refine ⟨norm_pos_iff.mp (by linarith [A_bound w hw]),norm_pos_iff.mp (by linarith [B_bound w hw]),?_⟩
  intro he
  have h4 := pow_le_pow_left₀ (norm_nonneg w) hw 4
  have hn := congrArg norm he
  rw [norm_pow,norm_one] at hn
  norm_num at h4
  linarith

theorem E_bound (w : ℂ) (hw : ‖w‖≤1/10) : ‖E w‖≤128 := by
  have h4 := pow_le_pow_left₀ (norm_nonneg w) hw 4
  have ht : ‖w^4-1‖≤‖w‖^4+1 := by
    calc
      _ ≤ ‖w^4‖+‖(1:ℂ)‖ := norm_sub_le _ _
      _ = _ := by rw [norm_pow,norm_one]
  have hb : ‖w^4-1‖≤10001/10000 := by norm_num at h4;linarith
  have hp := pow_le_pow_left₀ (norm_nonneg (w^4-1)) hb 4
  simp only [E,norm_mul,norm_pow]
  norm_num at hp ⊢
  linarith

theorem g_bound (w : ℂ) (hw : ‖w‖≤1/10) : ‖g w‖≤256 := by
  have ha := A_bound w hw
  have hap : 0<‖A w‖^3 := by positivity
  have hpow := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤9/10) ha 3
  rw [g,norm_div,norm_pow]
  apply (div_le_iff₀ hap).2
  linarith [E_bound w hw]

theorem argument_bound (w : ℂ) (hw : ‖w‖≤1/10) : ‖w^4*g w‖≤1/4 := by
  have h4 := pow_le_pow_left₀ (norm_nonneg w) hw 4
  rw [norm_mul,norm_pow]
  have he := mul_le_mul h4 (g_bound w hw) (norm_nonneg _) (by positivity)
  norm_num at he
  linarith

/-- The positive real principal eighth power is bounded by its exact fourth-base power. -/
theorem realPower_bound (x : ℝ) (hx : 0<x) (hb : x≤65536) :
    ThinPartVertexRealDensity.realPower x (1/8)≤4 := by
  have hl := Real.log_le_log hx hb
  have he : Real.log (65536:ℝ)=8*Real.log 4 := by
    have hp := Real.log_pow (4:ℝ) 8
    norm_num at hp
    linarith
  rw [he] at hl
  unfold ThinPartVertexRealDensity.realPower
  calc
    _ ≤ Real.exp (Real.log 4) := Real.exp_le_exp.mpr (by linarith)
    _ = 4 := Real.exp_log (by norm_num)

/-- Actual source norm equals the absolute signed radial parameter on the real slice. -/
theorem source_norm (p : ThinPartFermi.Plane) (hc : Real.cos p.2≠0) :
    ‖z (ThinPartComplexVertex.ofReal p)‖=|ThinPartVertexRealDensity.realR p| := by
  have hp := ThinPartComplexVertex.ofReal_safe p hc
  have he := (ThinPartComplexVertex.source_arguments _ hp).1
  change z (ThinPartComplexVertex.ofReal p)=_ at he
  have hf : z (ThinPartComplexVertex.ofReal p)=ThinPartVertexDensityFactor.R (ThinPartComplexVertex.ofReal p)*
      Complex.exp ((p.2:ℂ)*I) := by
    rw [he]
    unfold ThinPartVertexDensityFactor.R ThinPartVertexResidualDensity.radius
    dsimp only [ThinPartComplexVertex.ofReal]
    ring
  rw [hf,norm_mul,ThinPartVertexRealDensity.R_ofReal,Complex.norm_real,Real.norm_eq_abs]
  simp [Complex.norm_exp]

/-- The full actual principal root factor has a derived source-coordinate bound. -/
theorem pairedRoot_bound (p : ThinPartFermi.Plane) (hc : Real.cos p.2≠0)
    (hz : ‖z (ThinPartComplexVertex.ofReal p)‖≤1/10) :
    ‖ThinPartVertexDensityFactor.pairedRoot (ThinPartComplexVertex.ofReal p)‖≤
      4*‖z (ThinPartComplexVertex.ofReal p)‖ := by
  have hg := ThinPartVertexDensityFactor.g_ne _ (exclusions _ hz).1 (exclusions _ hz).2.2
  have hpos : 0<‖g (z (ThinPartComplexVertex.ofReal p))‖^2 := sq_pos_of_pos (norm_pos_iff.mpr hg)
  have hb : ‖g (z (ThinPartComplexVertex.ofReal p))‖^2≤65536 := by
    nlinarith [g_bound _ hz,norm_nonneg (g (z (ThinPartComplexVertex.ofReal p)))]
  rw [ThinPartVertexRealDensity.pairedRoot_ofReal,Complex.norm_real,Real.norm_eq_abs,abs_mul,
    abs_of_pos (ThinPartVertexRealDensity.realPower_pos _ _),←source_norm p hc]
  nlinarith [realPower_bound _ hpos hb,norm_nonneg (z (ThinPartComplexVertex.ofReal p))]

/-- Positive explicit source-coordinate radius, with slack for the strict root budget. -/
def diskRadius : ℝ := min (1/10) (ThinPartVertexChartConstants.cA/(32*|ThinPartVertexChartConstants.cB|))

theorem diskRadius_pos : 0<diskRadius := by
  unfold diskRadius
  exact lt_min (by norm_num) (div_pos ThinPartVertexChartConstants.cA_pos
    (mul_pos (by norm_num) (abs_pos.mpr ThinPartVertexChartConstants.cB_neg.ne)))

/-- All geometry and denominator conditions are derived from this single actual disk. -/
theorem disk_conditions (p : ThinPartFermi.Plane) (hc : Real.cos p.2≠0)
    (hp : ‖z (ThinPartComplexVertex.ofReal p)‖≤diskRadius) :
    A (z (ThinPartComplexVertex.ofReal p))≠0 ∧ B (z (ThinPartComplexVertex.ofReal p))≠0 ∧
    z (ThinPartComplexVertex.ofReal p)^4≠1 ∧ ‖zeta (ThinPartComplexVertex.ofReal p)‖≤1/4 ∧
    4*|ThinPartVertexChartConstants.cB| *‖ThinPartVertexDensityFactor.pairedRoot
      (ThinPartComplexVertex.ofReal p)‖<ThinPartVertexChartConstants.cA := by
  have hz : ‖z (ThinPartComplexVertex.ofReal p)‖≤1/10 := hp.trans (min_le_left _ _)
  have hr := hp.trans (min_le_right _ _)
  have hab : 0 < |ThinPartVertexChartConstants.cB| := abs_pos.mpr ThinPartVertexChartConstants.cB_neg.ne
  have he := (le_div_iff₀ (mul_pos (by norm_num : (0:ℝ)<32) hab)).mp hr
  have ht := pairedRoot_bound p hc hz
  have hb : 4*|ThinPartVertexChartConstants.cB| *‖ThinPartVertexDensityFactor.pairedRoot
      (ThinPartComplexVertex.ofReal p)‖<ThinPartVertexChartConstants.cA := by
    nlinarith [ThinPartVertexChartConstants.cA_pos]
  exact ⟨(exclusions _ hz).1,(exclusions _ hz).2.1,(exclusions _ hz).2.2,argument_bound _ hz,hb⟩

theorem disk_density_pos (p : ThinPartFermi.Plane) (hc : Real.cos p.2≠0)
    (hp : ‖z (ThinPartComplexVertex.ofReal p)‖≤diskRadius) :
    0<(ThinPartVertexHypergeometric.density (ThinPartComplexVertex.ofReal p)).re := by
  obtain ⟨ha,hB,hz,ht,hb⟩ := disk_conditions p hc hp
  exact ThinPartVertexDenominator.real_density_pos p ha hz hB ht hb

theorem disk_residual_analytic {ι : Type*} (s : Finset ι) (coef : ι → ℂ)
    (a b : ι → ℕ) (c d : ι → Fin 2) (i j k : Fin 3) (sigma : ℂ) (p : ThinPartFermi.Plane)
    (hc : Real.cos p.2≠0) (hp : ‖z (ThinPartComplexVertex.ofReal p)‖≤diskRadius) :
    AnalyticAt ℂ (ThinPartVertexResidualDensity.residual ThinPartVertexHypergeometric.density sigma
      (ThinPartComplexResidual.finiteTrial s coef a b c d i j k)) (ThinPartComplexVertex.ofReal p) := by
  obtain ⟨ha,hB,hz,ht,hb⟩ := disk_conditions p hc hp
  exact ThinPartVertexDenominator.finite_real_residual_analytic s coef a b c d i j k sigma p hc ha hz hB ht hb

/-- A closed real parameter rectangle lies inside the explicit source disk. -/
theorem rectangle_inclusion (p : ThinPartFermi.Plane)
    (hs : |p.1|≤diskRadius) (ht : p.2∈Icc 0 (Real.pi/4)) :
    Real.cos p.2≠0 ∧ ‖z (ThinPartComplexVertex.ofReal p)‖≤diskRadius := by
  have hpi := Real.pi_pos
  have hc : 1/2≤Real.cos p.2 := by
    have hm := Real.antitoneOn_cos ⟨ht.1,by linarith [ht.2]⟩
      (show Real.pi/3∈Icc 0 Real.pi by constructor <;> linarith) (by linarith [ht.2])
    simpa only [Real.cos_pi_div_three] using hm
  have hcpos : 0<Real.cos p.2 := by linarith
  have hn := ThinPartGnomonicJacobian.H_pos (ThinPartGnomonicJacobian.polarPlane p)
  have hn1 : 1≤ThinPartGnomonicJacobian.H (ThinPartGnomonicJacobian.polarPlane p) := by
    have he := ThinPartGnomonicJacobian.H_sq (ThinPartGnomonicJacobian.polarPlane p)
    nlinarith [sq_nonneg (ThinPartGnomonicJacobian.polarPlane p).1,
      sq_nonneg (ThinPartGnomonicJacobian.polarPlane p).2]
  refine ⟨hcpos.ne',?_⟩
  rw [source_norm p hcpos.ne',ThinPartVertexRealDensity.realR,abs_div,abs_div,
    abs_of_pos hcpos,abs_of_pos (by linarith : 0<ThinPartGnomonicJacobian.H (ThinPartGnomonicJacobian.polarPlane p)+1),div_div]
  apply le_trans _ hs
  apply (div_le_iff₀ (mul_pos hcpos (by linarith))).2
  have hd : 1≤Real.cos p.2*(ThinPartGnomonicJacobian.H (ThinPartGnomonicJacobian.polarPlane p)+1) := by nlinarith
  nlinarith [abs_nonneg p.1]

theorem rectangle_density_pos (p : ThinPartFermi.Plane)
    (hs : |p.1|≤diskRadius) (ht : p.2∈Icc 0 (Real.pi/4)) :
    0<(ThinPartVertexHypergeometric.density (ThinPartComplexVertex.ofReal p)).re :=
  disk_density_pos p (rectangle_inclusion p hs ht).1 (rectangle_inclusion p hs ht).2

theorem rectangle_residual_analytic {ι : Type*} (s : Finset ι) (coef : ι → ℂ)
    (a b : ι → ℕ) (c d : ι → Fin 2) (i j k : Fin 3) (sigma : ℂ) (p : ThinPartFermi.Plane)
    (hs : |p.1|≤diskRadius) (ht : p.2∈Icc 0 (Real.pi/4)) :
    AnalyticAt ℂ (ThinPartVertexResidualDensity.residual ThinPartVertexHypergeometric.density sigma
      (ThinPartComplexResidual.finiteTrial s coef a b c d i j k)) (ThinPartComplexVertex.ofReal p) :=
  disk_residual_analytic s coef a b c d i j k sigma p (rectangle_inclusion p hs ht).1 (rectangle_inclusion p hs ht).2

theorem nonvertex_model :
    z (ThinPartComplexVertex.ofReal (diskRadius/2,0))≠0 ∧
    0<(ThinPartVertexHypergeometric.density (ThinPartComplexVertex.ofReal (diskRadius/2,0))).re := by
  have hs : |diskRadius/2|≤diskRadius := by rw [abs_of_pos (by linarith [diskRadius_pos])];linarith [diskRadius_pos]
  have ht : (0:ℝ)∈Icc 0 (Real.pi/4) := ⟨le_rfl,by positivity⟩
  refine ⟨?_,rectangle_density_pos _ hs ht⟩
  apply norm_pos_iff.mp
  rw [source_norm _ (by norm_num)]
  apply abs_pos.mpr
  unfold ThinPartVertexRealDensity.realR
  dsimp only
  apply div_ne_zero
  · apply div_ne_zero (by linarith [diskRadius_pos]) (by norm_num)
  · linarith [ThinPartGnomonicJacobian.H_pos (ThinPartGnomonicJacobian.polarPlane (diskRadius/2,0))]

/-- The explicit closed rectangle has an actual integrable continued residual,
not merely an identity of totalized integrals. -/
theorem rectangle_residual_integrable {ι : Type*} (s : Finset ι) (coef : ι → ℂ)
    (a b : ι → ℕ) (c d : ι → Fin 2) (i j k : Fin 3) (sigma : ℂ) :
    MeasureTheory.IntegrableOn (fun p : ThinPartFermi.Plane =>
      ThinPartVertexResidualDensity.residual ThinPartVertexHypergeometric.density sigma
        (ThinPartComplexResidual.finiteTrial s coef a b c d i j k) (ThinPartComplexVertex.ofReal p))
      (Icc (-diskRadius) diskRadius ×ˢ Icc 0 (Real.pi/4)) := by
  have hr : Continuous (ThinPartComplexVertex.ofReal : ThinPartFermi.Plane → ℂ × ℂ) := by
    unfold ThinPartComplexVertex.ofReal
    fun_prop
  have hcont : ContinuousOn (fun p : ThinPartFermi.Plane =>
      ThinPartVertexResidualDensity.residual ThinPartVertexHypergeometric.density sigma
        (ThinPartComplexResidual.finiteTrial s coef a b c d i j k) (ThinPartComplexVertex.ofReal p))
      (Icc (-diskRadius) diskRadius ×ˢ Icc 0 (Real.pi/4)) := by
    intro p hp
    have habs : |p.1|≤diskRadius := abs_le.mpr hp.1
    exact ((rectangle_residual_analytic s coef a b c d i j k sigma p habs hp.2).continuousAt.comp
      hr.continuousAt).continuousWithinAt
  exact hcont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)

end Bolza.ThinPartVertexSmallDisk
