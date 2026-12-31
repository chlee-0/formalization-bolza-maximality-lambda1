/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartVertexRealDensity

/-! Coefficient-derived local Gauss bounds and an explicit sufficient budget for
nonvanishing of the literal vertex denominator. No full chamber is asserted. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
namespace Bolza.ThinPartVertexDenominator
open Set Topology Filter Complex
open ThinPartVertexHypergeometric (h H)
local notation "CP" => ℂ × ℂ

/-- Monotonicity of positive real ascending Pochhammer values. -/
theorem pochhammer_mono (n : ℕ) (a b : ℝ) (ha : 0<a) (hab : a≤b) :
    (ascPochhammer ℝ n).eval a≤(ascPochhammer ℝ n).eval b := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_succ_eval,ascPochhammer_succ_eval]
    exact mul_le_mul ih (by linarith) (by positivity)
      (ascPochhammer_pos n b (ha.trans_le hab)).le

theorem pochhammer_ofReal (a : ℝ) (n : ℕ) :
    (ascPochhammer ℂ n).eval (a:ℂ)=(((ascPochhammer ℝ n).eval a:ℝ):ℂ) := by
  induction n with
  | zero => simp
  | succ n ih => simp [ascPochhammer_succ_eval,ih]

theorem coefficient_ofReal (a b c : ℝ) (n : ℕ) :
    ordinaryHypergeometricCoefficient (a:ℂ) (b:ℂ) (c:ℂ) n=
      ((ordinaryHypergeometricCoefficient a b c n:ℝ):ℂ) := by
  simp [ordinaryHypergeometricCoefficient,pochhammer_ofReal]

theorem coefficient_bounds (a b c : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0<c)
    (hac : a≤c) (hb1 : b≤1) (n : ℕ) :
    0≤ordinaryHypergeometricCoefficient a b c n ∧ ordinaryHypergeometricCoefficient a b c n≤1 := by
  have hca := (ascPochhammer_pos n a ha)
  have hcb := (ascPochhammer_pos n b hb)
  have hcc := (ascPochhammer_pos n c hc)
  have hf : 0<(n.factorial:ℝ) := by positivity
  have he : ordinaryHypergeometricCoefficient a b c n=
      ((ascPochhammer ℝ n).eval a/(ascPochhammer ℝ n).eval c)*
      ((ascPochhammer ℝ n).eval b/(n.factorial:ℝ)) := by
    unfold ordinaryHypergeometricCoefficient
    field_simp
  rw [he]
  refine ⟨by positivity,?_⟩
  have h1 := (div_le_one hcc).2 (pochhammer_mono n a c ha hac)
  have h2 : (ascPochhammer ℝ n).eval b/(n.factorial:ℝ)≤1 := by
    apply (div_le_one hf).2
    simpa only [ascPochhammer_eval_one] using pochhammer_mono n b 1 hb hb1
  nlinarith [div_nonneg hca.le hcc.le,div_nonneg hcb.le hf.le]

theorem coefficient_norm_le (a b c : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0<c)
    (hac : a≤c) (hb1 : b≤1) (n : ℕ) :
    ‖ordinaryHypergeometricCoefficient (a:ℂ) (b:ℂ) (c:ℂ) n‖≤1 := by
  rw [coefficient_ofReal,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (coefficient_bounds a b c ha hb hc hac hb1 n).1]
  exact (coefficient_bounds a b c ha hb hc hac hb1 n).2

/-- Actual geometric-series remainder bound; no supplied Gauss enclosure. -/
theorem gauss_sub_one_bound (a b c : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0<c)
    (hac : a≤c) (hb1 : b≤1) (w : ℂ) (r : ℝ) (hr : r<1) (hw : ‖w‖≤r) :
    ‖ordinaryHypergeometric (a:ℂ) (b:ℂ) (c:ℂ) w-1‖≤r/(1-r) := by
  let p := ordinaryHypergeometricSeries ℂ (a:ℂ) (b:ℂ) (c:ℂ)
  have hrad : p.radius=1 := ThinPartVertexHypergeometric.positive_parameters_radius a b c ha hb hc
  have hm : w∈Metric.eball (0:ℂ) p.radius := by
    rw [hrad]
    simpa only [←ENNReal.coe_one,Metric.eball_coe,NNReal.coe_one,Metric.mem_ball,dist_zero_right]
      using hw.trans_lt hr
  have hs : HasSum (fun n => ordinaryHypergeometricCoefficient (a:ℂ) (b:ℂ) (c:ℂ) n*w^n)
      (ordinaryHypergeometric (a:ℂ) (b:ℂ) (c:ℂ) w) := by
    simpa only [p,ordinaryHypergeometric,ordinaryHypergeometricSeries_apply_eq,smul_eq_mul] using p.hasSum hm
  have hbound : ∀ n,‖ordinaryHypergeometricCoefficient (a:ℂ) (b:ℂ) (c:ℂ) n*w^n‖≤1*r^n := by
    intro n
    rw [norm_mul,norm_pow,one_mul]
    calc
      _ ≤ 1*‖w‖^n := mul_le_mul_of_nonneg_right (coefficient_norm_le a b c ha hb hc hac hb1 n) (by positivity)
      _ ≤ r^n := by simpa using pow_le_pow_left₀ (norm_nonneg w) hw n
  have hv := norm_sub_le_of_geometric_bound_of_hasSum hr hbound hs 1
  simpa [ordinaryHypergeometricCoefficient,norm_sub_rev] using hv

theorem h_quarter (w : ℂ) (hw : ‖w‖≤1/4) : ‖h w-1‖≤1/3 := by
  have he := gauss_sub_one_bound ThinPartVertexChartConstants.a ThinPartVertexChartConstants.b
    ThinPartVertexChartConstants.c (by norm_num [ThinPartVertexChartConstants.a])
    (by norm_num [ThinPartVertexChartConstants.b]) (by norm_num [ThinPartVertexChartConstants.c])
    (by norm_num [ThinPartVertexChartConstants.a,ThinPartVertexChartConstants.c])
    (by norm_num [ThinPartVertexChartConstants.b]) w (1/4) (by norm_num) hw
  norm_num at he
  exact he

theorem H_quarter (w : ℂ) (hw : ‖w‖≤1/4) : ‖H w-1‖≤1/3 := by
  have he := gauss_sub_one_bound (ThinPartVertexChartConstants.c2-ThinPartVertexChartConstants.a)
    (ThinPartVertexChartConstants.c2-ThinPartVertexChartConstants.b)
    (ThinPartVertexChartConstants.c2-ThinPartVertexChartConstants.a-ThinPartVertexChartConstants.b+1)
    (by norm_num [ThinPartVertexChartConstants.a,ThinPartVertexChartConstants.b,ThinPartVertexChartConstants.c,ThinPartVertexChartConstants.c2])
    (by norm_num [ThinPartVertexChartConstants.a,ThinPartVertexChartConstants.b,ThinPartVertexChartConstants.c,ThinPartVertexChartConstants.c2])
    (by norm_num [ThinPartVertexChartConstants.a,ThinPartVertexChartConstants.b,ThinPartVertexChartConstants.c,ThinPartVertexChartConstants.c2])
    (by norm_num [ThinPartVertexChartConstants.a,ThinPartVertexChartConstants.b,ThinPartVertexChartConstants.c,ThinPartVertexChartConstants.c2])
    (by norm_num [ThinPartVertexChartConstants.a,ThinPartVertexChartConstants.b,ThinPartVertexChartConstants.c,ThinPartVertexChartConstants.c2])
    w (1/4) (by norm_num) hw
  norm_num at he
  simpa only [H,Complex.ofReal_sub,Complex.ofReal_add,Complex.ofReal_one] using he

theorem h_lower (w : ℂ) (hw : ‖w‖≤1/4) : 2/3≤‖h w‖ := by
  have ht := norm_sub_norm_le (1:ℂ) (h w)
  rw [norm_one,norm_sub_rev] at ht
  linarith [h_quarter w hw]

theorem H_upper (w : ℂ) (hw : ‖w‖≤1/4) : ‖H w‖≤4/3 := by
  have ht := norm_sub_le (H w-1) (-1:ℂ)
  norm_num at ht
  linarith [H_quarter w hw]


/-- An explicit actual denominator lower bound, derived from Gauss coefficients. -/
theorem denominator_lower (p : CP)
    (hz : ‖ThinPartVertexDensityFactor.zeta p‖≤1/4)
    (hs : ‖ThinPartVertexDensityFactor.zetas p‖≤1/4) :
    (4/9)*ThinPartVertexChartConstants.cA-
      (16/9)*|ThinPartVertexChartConstants.cB| *‖ThinPartVertexDensityFactor.pairedRoot p‖ ≤
    ‖ThinPartVertexDensityFactor.denominator ThinPartVertexChartConstants.cA
      ThinPartVertexChartConstants.cB h H p‖ := by
  let A : ℂ := ThinPartVertexChartConstants.cA*h (ThinPartVertexDensityFactor.zeta p)*
    h (ThinPartVertexDensityFactor.zetas p)
  let B : ℂ := ThinPartVertexChartConstants.cB*ThinPartVertexDensityFactor.pairedRoot p*
    H (ThinPartVertexDensityFactor.zeta p)*H (ThinPartVertexDensityFactor.zetas p)
  have hA : (4/9)*ThinPartVertexChartConstants.cA≤‖A‖ := by
    calc
      _ = ThinPartVertexChartConstants.cA*(2/3)*(2/3) := by ring
      _ ≤ ThinPartVertexChartConstants.cA*‖h (ThinPartVertexDensityFactor.zeta p)‖*
          ‖h (ThinPartVertexDensityFactor.zetas p)‖ := by
        exact mul_le_mul
          (mul_le_mul_of_nonneg_left (h_lower _ hz) ThinPartVertexChartConstants.cA_pos.le)
          (h_lower _ hs) (by norm_num)
          (mul_nonneg ThinPartVertexChartConstants.cA_pos.le (norm_nonneg _))
      _ = _ := by simp [A,norm_mul,abs_of_pos ThinPartVertexChartConstants.cA_pos]
  have hB : ‖B‖≤(16/9)*|ThinPartVertexChartConstants.cB| *‖ThinPartVertexDensityFactor.pairedRoot p‖ := by
    simp only [B,norm_mul,Complex.norm_real,Real.norm_eq_abs]
    calc
      _ ≤ |ThinPartVertexChartConstants.cB| *‖ThinPartVertexDensityFactor.pairedRoot p‖*(4/3)*(4/3) := by
        gcongr
        · exact H_upper _ hz
        · exact H_upper _ hs
      _ = _ := by ring
  have ht : ‖A‖-‖B‖≤‖A+B‖ := by
    simpa only [norm_neg,sub_neg_eq_add] using norm_sub_norm_le A (-B)
  change ‖A‖-‖B‖≤‖ThinPartVertexDensityFactor.denominator ThinPartVertexChartConstants.cA
    ThinPartVertexChartConstants.cB h H p‖ at ht
  linarith

theorem denominator_ne (p : CP)
    (hz : ‖ThinPartVertexDensityFactor.zeta p‖≤1/4)
    (hs : ‖ThinPartVertexDensityFactor.zetas p‖≤1/4)
    (hb : 4*|ThinPartVertexChartConstants.cB| *‖ThinPartVertexDensityFactor.pairedRoot p‖<
      ThinPartVertexChartConstants.cA) :
    ThinPartVertexDensityFactor.denominator ThinPartVertexChartConstants.cA
      ThinPartVertexChartConstants.cB h H p≠0 := by
  apply norm_pos_iff.mp
  have hl := denominator_lower p hz hs
  have hp : 0<(4/9)*ThinPartVertexChartConstants.cA-
      (16/9)*|ThinPartVertexChartConstants.cB| *‖ThinPartVertexDensityFactor.pairedRoot p‖ := by nlinarith
  exact hp.trans_le hl

/-- The explicit norm budget replaces the opaque denominator exclusion in the
actual complex finite-residual endpoint. -/
theorem finite_residual_analytic {ι : Type*} (s : Finset ι) (coef : ι → ℂ)
    (a b : ι → ℕ) (c d : ι → Fin 2) (i j k : Fin 3) (sigma : ℂ) (p : CP)
    (hp : p∈ThinPartComplexVertex.safe)
    (ha : ThinPartVertexDensityFactor.A (ThinPartVertexDensityFactor.z p)≠0)
    (has : ThinPartVertexDensityFactor.A (ThinPartVertexDensityFactor.zs p)≠0)
    (hz : ThinPartVertexDensityFactor.z p^4≠1) (hs : ThinPartVertexDensityFactor.zs p^4≠1)
    (hB : ThinPartVertexDensityFactor.B (ThinPartVertexDensityFactor.z p)≠0)
    (hBs : ThinPartVertexDensityFactor.B (ThinPartVertexDensityFactor.zs p)≠0)
    (hg : ThinPartVertexDensityFactor.gg p∈slitPlane)
    (hc : ThinPartVertexDensityFactor.cutProduct p∈slitPlane)
    (ht : ‖ThinPartVertexDensityFactor.zeta p‖≤1/4)
    (hts : ‖ThinPartVertexDensityFactor.zetas p‖≤1/4)
    (hb : 4*|ThinPartVertexChartConstants.cB| *‖ThinPartVertexDensityFactor.pairedRoot p‖<
      ThinPartVertexChartConstants.cA) :
    AnalyticAt ℂ (ThinPartVertexResidualDensity.residual ThinPartVertexHypergeometric.density sigma
      (ThinPartComplexResidual.finiteTrial s coef a b c d i j k)) p :=
  ThinPartVertexHypergeometric.finite_residual_analytic s coef a b c d i j k sigma p hp ha has hz hs hB hBs hg hc
    (by linarith) (by linarith) (denominator_ne p ht hts hb)

/-- On real parameters, the partner and cut obligations are derived as before. -/
theorem finite_real_residual_analytic {ι : Type*} (s : Finset ι) (coef : ι → ℂ)
    (a b : ι → ℕ) (c d : ι → Fin 2) (i j k : Fin 3) (sigma : ℂ) (p : ThinPartFermi.Plane)
    (hc : Real.cos p.2≠0)
    (ha : ThinPartVertexDensityFactor.A (ThinPartVertexDensityFactor.z (ThinPartComplexVertex.ofReal p))≠0)
    (hz : ThinPartVertexDensityFactor.z (ThinPartComplexVertex.ofReal p)^4≠1)
    (hB : ThinPartVertexDensityFactor.B (ThinPartVertexDensityFactor.z (ThinPartComplexVertex.ofReal p))≠0)
    (ht : ‖ThinPartVertexDensityFactor.zeta (ThinPartComplexVertex.ofReal p)‖≤1/4)
    (hb : 4*|ThinPartVertexChartConstants.cB| *‖ThinPartVertexDensityFactor.pairedRoot
      (ThinPartComplexVertex.ofReal p)‖<ThinPartVertexChartConstants.cA) :
    AnalyticAt ℂ (ThinPartVertexResidualDensity.residual ThinPartVertexHypergeometric.density sigma
      (ThinPartComplexResidual.finiteTrial s coef a b c d i j k)) (ThinPartComplexVertex.ofReal p) := by
  have hts : ‖ThinPartVertexDensityFactor.zetas (ThinPartComplexVertex.ofReal p)‖≤1/4 := by
    simpa only [ThinPartVertexRealDensity.arguments_conj,Complex.norm_conj] using ht
  exact ThinPartVertexRealDensity.finite_real_residual_analytic s coef a b c d i j k sigma p hc ha hz hB
    (by linarith) (denominator_ne _ ht hts hb)


/-- The same explicit budget gives strict real density positivity without a
supplied denominator exclusion. -/
theorem real_density_pos (p : ThinPartFermi.Plane)
    (ha : ThinPartVertexDensityFactor.A (ThinPartVertexDensityFactor.z (ThinPartComplexVertex.ofReal p))≠0)
    (hz : ThinPartVertexDensityFactor.z (ThinPartComplexVertex.ofReal p)^4≠1)
    (hB : ThinPartVertexDensityFactor.B (ThinPartVertexDensityFactor.z (ThinPartComplexVertex.ofReal p))≠0)
    (ht : ‖ThinPartVertexDensityFactor.zeta (ThinPartComplexVertex.ofReal p)‖≤1/4)
    (hb : 4*|ThinPartVertexChartConstants.cB| *‖ThinPartVertexDensityFactor.pairedRoot
      (ThinPartComplexVertex.ofReal p)‖<ThinPartVertexChartConstants.cA) :
    0<(ThinPartVertexHypergeometric.density (ThinPartComplexVertex.ofReal p)).re := by
  have hts : ‖ThinPartVertexDensityFactor.zetas (ThinPartComplexVertex.ofReal p)‖≤1/4 := by
    simpa only [ThinPartVertexRealDensity.arguments_conj,Complex.norm_conj] using ht
  exact ThinPartVertexRealDensity.density_re_pos p ha hz hB (denominator_ne _ ht hts hb)

theorem nonreal_component_model :
    2/3≤‖h (I/8)‖ ∧ ‖H (I/8)‖≤4/3 ∧ h (I/8)≠0 := by
  have hp : ‖(I/8:ℂ)‖≤1/4 := by norm_num [norm_div]
  have hh := h_lower _ hp
  refine ⟨hh,H_upper _ hp,?_⟩
  exact norm_pos_iff.mp (by linarith)

theorem vertex_budget (theta : ℝ) :
    let p := ThinPartComplexVertex.ofReal (0,theta)
    ‖ThinPartVertexDensityFactor.zeta p‖≤1/4 ∧
    ‖ThinPartVertexDensityFactor.zetas p‖≤1/4 ∧
    4*|ThinPartVertexChartConstants.cB| *‖ThinPartVertexDensityFactor.pairedRoot p‖<ThinPartVertexChartConstants.cA ∧
    ThinPartVertexDensityFactor.denominator ThinPartVertexChartConstants.cA
      ThinPartVertexChartConstants.cB h H p≠0 := by
  dsimp only
  obtain ⟨hz,hs,hr,hg,ht,hts,hc⟩ := ThinPartVertexDensityFactor.vertex_arguments theta
  have hp : ThinPartVertexDensityFactor.pairedRoot (ThinPartComplexVertex.ofReal (0,theta))=0 := by
    simp [ThinPartVertexDensityFactor.pairedRoot,hr]
  have hb : 4*|ThinPartVertexChartConstants.cB| *‖ThinPartVertexDensityFactor.pairedRoot
      (ThinPartComplexVertex.ofReal (0,theta))‖<ThinPartVertexChartConstants.cA := by
    simpa only [hp,norm_zero,mul_zero] using ThinPartVertexChartConstants.cA_pos
  exact ⟨by rw [ht];norm_num,by rw [hts];norm_num,hb,
    denominator_ne _ (by rw [ht];norm_num) (by rw [hts];norm_num) hb⟩

end Bolza.ThinPartVertexDenominator
