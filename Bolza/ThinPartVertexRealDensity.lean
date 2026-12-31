/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartVertexHypergeometric

/-! Real conjugation laws of the local Gauss series and literal vertex density.
These value identities do not construct a global cut-plane continuation. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
namespace Bolza.ThinPartVertexRealDensity
open Set Topology Filter Complex
open scoped ComplexConjugate
open ThinPartVertexHypergeometric (h H density)
open ThinPartVertexDensityFactor (z zs g lead zeta zetas gg cutProduct)
local notation "Plane" => ThinPartFermi.Plane
local notation "ofReal" => ThinPartComplexVertex.ofReal

/-- Exact conjugation of the real-parameter Pochhammer values. -/
theorem pochhammer_conj (r : ℝ) (n : ℕ) :
    conj ((ascPochhammer ℂ n).eval (r:ℂ))=(ascPochhammer ℂ n).eval (r:ℂ) := by
  induction n with
  | zero => simp
  | succ n ih => simp [ascPochhammer_succ_eval,ih]

theorem coefficient_conj (a b c : ℝ) (n : ℕ) :
    conj (ordinaryHypergeometricCoefficient (a:ℂ) (b:ℂ) (c:ℂ) n)=
      ordinaryHypergeometricCoefficient (a:ℂ) (b:ℂ) (c:ℂ) n := by
  simp [ordinaryHypergeometricCoefficient,pochhammer_conj]

/-- The series sum respects conjugation, including its total-function junk values.
Analytic use still requires the convergence-domain hypotheses. -/
theorem hypergeometric_conj (a b c : ℝ) (w : ℂ) :
    ordinaryHypergeometric (a:ℂ) (b:ℂ) (c:ℂ) (conj w)=
      conj (ordinaryHypergeometric (a:ℂ) (b:ℂ) (c:ℂ) w) := by
  simp only [ordinaryHypergeometric_eq_tsum]
  rw [conj_tsum]
  apply tsum_congr
  intro n
  simp [smul_eq_mul,pochhammer_conj]

theorem h_conj (w : ℂ) : h (conj w)=conj (h w) := hypergeometric_conj _ _ _ w
theorem H_conj (w : ℂ) : H (conj w)=conj (H w) := hypergeometric_conj _ _ _ w

theorem rational_conj (w : ℂ) :
    g (conj w)=conj (g w) ∧ lead (conj w)=conj (lead w) := by
  simp [g,lead,ThinPartVertexDensityFactor.gp,ThinPartVertexDensityFactor.A,
    ThinPartVertexDensityFactor.E,ThinPartVertexDensityFactor.Ap,ThinPartVertexDensityFactor.Ep,map_ofNat]

theorem partners_conj (p : Plane) : zs (ofReal p)=conj (z (ofReal p)) := by
  unfold z zs
  rw [ThinPartComplexVertex.project_ofReal]
  simp [ThinPartComplexVertex.ofReal,sub_eq_add_neg]

theorem arguments_conj (p : Plane) : zetas (ofReal p)=conj (zeta (ofReal p)) := by
  simp only [zetas,zeta,partners_conj,(rational_conj _).1,map_mul,map_pow]

theorem product_norms (p : Plane) :
    gg (ofReal p)=(‖g (z (ofReal p))‖^2:ℝ) ∧
    cutProduct (ofReal p)=(‖1-zeta (ofReal p)‖^2:ℝ) := by
  constructor
  · simp only [gg,partners_conj,(rational_conj _).1,mul_conj',←Complex.ofReal_pow]
  · rw [cutProduct,arguments_conj]
    simpa only [map_sub,map_one,←Complex.ofReal_pow] using mul_conj' (1-zeta (ofReal p))

/-- The actual octahedral polynomial identity identifies the remaining cut factor. -/
theorem octahedral_identity (w : ℂ) : ThinPartVertexDensityFactor.A w^3-
    w^4*ThinPartVertexDensityFactor.E w=ThinPartVertexDensityFactor.B w^2 := by
  simp only [ThinPartVertexDensityFactor.A,ThinPartVertexDensityFactor.E,ThinPartVertexDensityFactor.B]
  ring

theorem one_sub_zeta (p : ℂ × ℂ) (ha : ThinPartVertexDensityFactor.A (z p)≠0) :
    1-zeta p=ThinPartVertexDensityFactor.B (z p)^2/ThinPartVertexDensityFactor.A (z p)^3 := by
  unfold zeta g
  field_simp [ha]
  linear_combination octahedral_identity (z p)

theorem one_sub_zeta_ne (p : ℂ × ℂ) (ha : ThinPartVertexDensityFactor.A (z p)≠0)
    (hb : ThinPartVertexDensityFactor.B (z p)≠0) : 1-zeta p≠0 := by
  rw [one_sub_zeta p ha]
  exact div_ne_zero (pow_ne_zero _ hb) (pow_ne_zero _ ha)

/-- Real conjugate geometry places both principal products on the positive real axis. -/
theorem real_component_cuts (p : Plane)
    (ha : ThinPartVertexDensityFactor.A (z (ofReal p))≠0) (hz : z (ofReal p)^4≠1)
    (hb : ThinPartVertexDensityFactor.B (z (ofReal p))≠0) :
    gg (ofReal p)∈slitPlane ∧ cutProduct (ofReal p)∈slitPlane := by
  have hg := ThinPartVertexDensityFactor.g_ne _ ha hz
  have hcut := one_sub_zeta_ne (ofReal p) ha hb
  constructor
  · rw [(product_norms p).1]
    apply mem_slitPlane_iff.mpr
    exact Or.inl (by simpa only [←Complex.ofReal_pow,Complex.ofReal_re] using sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hg))
  · rw [(product_norms p).2]
    apply mem_slitPlane_iff.mpr
    exact Or.inl (by simpa only [←Complex.ofReal_pow,Complex.ofReal_re] using sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hcut))

/-- Principal exponential-log power at a nonnegative real argument. -/
def realPower (x alpha : ℝ) : ℝ := Real.exp (Real.log x*alpha)

theorem power_ofReal (x : ℝ) (hx : 0≤x) (alpha : ℝ) :
    ThinPartVertexDensityFactor.power (x:ℂ) (alpha:ℂ)=(realPower x alpha:ℂ) := by
  rw [ThinPartVertexDensityFactor.power,←Complex.ofReal_log hx,←Complex.ofReal_mul,
    ←Complex.ofReal_exp]
  rfl

theorem realPower_pos (x alpha : ℝ) : 0<realPower x alpha := Real.exp_pos _

/-- Signed real radius factor; no positive-root interpretation is used for negative s. -/
def realR (p : Plane) : ℝ :=
  p.1/Real.cos p.2/(ThinPartGnomonicJacobian.H (ThinPartGnomonicJacobian.polarPlane p)+1)

theorem R_ofReal (p : Plane) : ThinPartVertexDensityFactor.R (ofReal p)=(realR p:ℂ) := by
  rw [ThinPartVertexDensityFactor.R,ThinPartComplexVertex.height_ofReal]
  simp [ThinPartVertexResidualDensity.radius,realR,ThinPartComplexVertex.ofReal,←Complex.ofReal_cos]

theorem pairedRoot_ofReal (p : Plane) :
    ThinPartVertexDensityFactor.pairedRoot (ofReal p)=
      (realR p*realPower (‖g (z (ofReal p))‖^2) (1/8):ℝ) := by
  rw [ThinPartVertexDensityFactor.pairedRoot,R_ofReal,(product_norms p).1]
  rw [show (1/8:ℂ)=((1/8:ℝ):ℂ) by norm_num,power_ofReal _ (sq_nonneg _) (1/8)]
  norm_cast

/-- The actual real denominator built from paired local Gauss values. Its sign
is not assumed; only its square occurs in the density. -/
def realDenominator (p : Plane) : ℝ :=
  ThinPartVertexChartConstants.cA*‖h (zeta (ofReal p))‖^2 +
  ThinPartVertexChartConstants.cB*realR p*realPower (‖g (z (ofReal p))‖^2) (1/8)*
    ‖H (zeta (ofReal p))‖^2

theorem denominator_ofReal (p : Plane) :
    ThinPartVertexDensityFactor.denominator ThinPartVertexChartConstants.cA
      ThinPartVertexChartConstants.cB h H (ofReal p)=(realDenominator p:ℂ) := by
  rw [ThinPartVertexDensityFactor.denominator,arguments_conj,h_conj,H_conj,pairedRoot_ofReal]
  calc
    _ = (ThinPartVertexChartConstants.cA:ℂ)*(h (zeta (ofReal p))*conj (h (zeta (ofReal p))))+
        (ThinPartVertexChartConstants.cB:ℂ)*(realR p:ℂ)*
          (realPower (‖g (z (ofReal p))‖^2) (1/8):ℂ)*
          (H (zeta (ofReal p))*conj (H (zeta (ofReal p)))) := by push_cast;ring
    _ = _ := by rw [mul_conj',mul_conj'];simp [realDenominator]

def realDensity (p : Plane) : ℝ :=
  4*ThinPartVertexChartConstants.k3^2*realPower (‖g (z (ofReal p))‖^2) (-7/8)*
    ‖lead (z (ofReal p))‖^2 /
    (realDenominator p^2*realPower (‖1-zeta (ofReal p)‖^2) (1/2))

theorem density_ofReal (p : Plane) : density (ofReal p)=(realDensity p:ℂ) := by
  rw [density,ThinPartVertexChartConstants.density,ThinPartVertexDensityFactor.density,
    denominator_ofReal,(product_norms p).1,(product_norms p).2,partners_conj,(rational_conj _).2]
  rw [show (-7/8:ℂ)=((-7/8:ℝ):ℂ) by norm_num,
    power_ofReal _ (sq_nonneg _) (-7/8),show (1/2:ℂ)=((1/2:ℝ):ℂ) by norm_num,
    power_ofReal _ (sq_nonneg _) (1/2)]
  calc
    _ = (4*(ThinPartVertexChartConstants.k3:ℂ)^2*
        (realPower (‖g (z (ofReal p))‖^2) (-7/8):ℂ)*
        (lead (z (ofReal p))*conj (lead (z (ofReal p))))) /
        ((realDenominator p:ℂ)^2*(realPower (‖1-zeta (ofReal p)‖^2) (1/2):ℂ)) := by ring
    _ = _ := by rw [mul_conj'];simp [realDensity]

theorem realDensity_pos (p : Plane) (hl : lead (z (ofReal p))≠0)
    (hd : realDenominator p≠0) : 0<realDensity p := by
  apply div_pos
  · exact mul_pos (mul_pos (mul_pos (by norm_num)
      (sq_pos_of_ne_zero ThinPartVertexChartConstants.k3_pos.ne')) (realPower_pos _ _))
      (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hl))
  · exact mul_pos (sq_pos_of_ne_zero hd) (realPower_pos _ _)


/-- Actual geometric zero exclusions derive the positive lead contribution. -/
theorem realDensity_pos_of_geometry (p : Plane)
    (ha : ThinPartVertexDensityFactor.A (z (ofReal p))≠0) (hz : z (ofReal p)^4≠1)
    (hb : ThinPartVertexDensityFactor.B (z (ofReal p))≠0) (hd : realDenominator p≠0) :
    0<realDensity p :=
  realDensity_pos p (ThinPartVertexDensityFactor.lead_ne _ ha hz hb) hd

theorem density_re_pos (p : Plane)
    (ha : ThinPartVertexDensityFactor.A (z (ofReal p))≠0) (hz : z (ofReal p)^4≠1)
    (hb : ThinPartVertexDensityFactor.B (z (ofReal p))≠0)
    (hd : ThinPartVertexDensityFactor.denominator ThinPartVertexChartConstants.cA
      ThinPartVertexChartConstants.cB h H (ofReal p)≠0) :
    0<(density (ofReal p)).re := by
  rw [density_ofReal,Complex.ofReal_re]
  apply realDensity_pos_of_geometry p ha hz hb
  intro he
  apply hd
  rw [denominator_ofReal,he,Complex.ofReal_zero]


/-- Unit-argument real-slice endpoint: the two product cuts, partner exclusions and
all component regularity are derived from actual one-sided geometry. -/
theorem finite_real_residual_analytic {ι : Type*} (s : Finset ι) (coef : ι → ℂ)
    (a b : ι → ℕ) (c d : ι → Fin 2) (i j k : Fin 3) (sigma : ℂ) (p : Plane)
    (hc : Real.cos p.2≠0)
    (ha : ThinPartVertexDensityFactor.A (z (ofReal p))≠0) (hz : z (ofReal p)^4≠1)
    (hb : ThinPartVertexDensityFactor.B (z (ofReal p))≠0) (ht : ‖zeta (ofReal p)‖<1)
    (hd : ThinPartVertexDensityFactor.denominator ThinPartVertexChartConstants.cA
      ThinPartVertexChartConstants.cB h H (ofReal p)≠0) :
    AnalyticAt ℂ (ThinPartVertexResidualDensity.residual density sigma
      (ThinPartComplexResidual.finiteTrial s coef a b c d i j k)) (ofReal p) := by
  have hp := ThinPartComplexVertex.ofReal_safe p hc
  have hAs : ThinPartVertexDensityFactor.A (zs (ofReal p))≠0 := by
    have he : ThinPartVertexDensityFactor.A (zs (ofReal p))=
        conj (ThinPartVertexDensityFactor.A (z (ofReal p))) := by
      rw [partners_conj]
      simp [ThinPartVertexDensityFactor.A,map_ofNat]
    rw [he]
    intro he
    apply ha
    simpa using congrArg (starRingEnd ℂ) he
  have hts : ‖zetas (ofReal p)‖<1 := by simpa only [arguments_conj,norm_conj] using ht
  obtain ⟨hg,hcut⟩ := real_component_cuts p ha hz hb
  have hP := ThinPartVertexHypergeometric.density_analytic (ofReal p) hp ha hAs hg hcut ht hts hd
  have hpos := density_re_pos p ha hz hb hd
  have hn : density (ofReal p)≠0 := by intro he;rw [he,zero_re] at hpos;exact lt_irrefl _ hpos
  exact ThinPartVertexResidualDensity.finite_residual_analytic s coef a b c d i j k _ sigma _ hp hP hn

theorem realDenominator_vertex (theta : ℝ) : realDenominator (0,theta)=ThinPartVertexChartConstants.cA := by
  apply Complex.ofReal_injective
  rw [←denominator_ofReal,ThinPartVertexDensityFactor.vertex_denominator _ _ _ _ _
    ThinPartVertexHypergeometric.h_zero]

def poleDensity : ℝ :=
  746496*ThinPartVertexChartConstants.k3^2*realPower 11664 (-7/8)/ThinPartVertexChartConstants.cA^2

theorem poleDensity_pos : 0<poleDensity := by
  exact div_pos (mul_pos (mul_pos (by norm_num)
    (sq_pos_of_ne_zero ThinPartVertexChartConstants.k3_pos.ne')) (realPower_pos _ _))
    (sq_pos_of_ne_zero ThinPartVertexChartConstants.cA_pos.ne')

theorem realDensity_vertex (theta : ℝ) : realDensity (0,theta)=poleDensity := by
  have h := ThinPartVertexHypergeometric.vertex_value theta
  rw [density_ofReal,show (11664:ℂ)=((11664:ℝ):ℂ) by norm_num,
    show (-7/8:ℂ)=((-7/8:ℝ):ℂ) by norm_num,power_ofReal _ (by norm_num) (-7/8)] at h
  apply Complex.ofReal_injective
  simpa only [poleDensity,Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_pow,
    Complex.ofReal_ofNat] using h

theorem realDensity_continuousAt_vertex (theta : ℝ) (hc : Real.cos theta≠0) :
    ContinuousAt realDensity (0,theta) := by
  have hcast : Continuous (fun p : Plane => ofReal p) := by
    unfold ThinPartComplexVertex.ofReal
    fun_prop
  have hp := (ThinPartVertexHypergeometric.vertex_analytic theta hc).continuousAt.comp hcast.continuousAt
  have hr := Complex.continuous_re.continuousAt.comp hp
  have he : (fun p : Plane => (density (ofReal p)).re)=realDensity := by
    funext p
    rw [density_ofReal,Complex.ofReal_re]
  change ContinuousAt (fun p : Plane => (density (ofReal p)).re) (0,theta) at hr
  rwa [he] at hr

/-- Strict positivity is derived on a genuine real neighborhood of every admitted
vertex direction. No numerical radius or installed physical metric is supplied. -/
theorem positive_vertex_neighborhood (theta : ℝ) (hc : Real.cos theta≠0) :
    ∃ r : ℝ,0<r ∧ ∀ p∈Metric.ball ((0,theta) : Plane) r,0<realDensity p := by
  have hp : 0<realDensity (0,theta) := by rw [realDensity_vertex];exact poleDensity_pos
  have he := (realDensity_continuousAt_vertex theta hc).eventually (Ioi_mem_nhds hp)
  obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp he
  exact ⟨r,hr,fun p hp => hsub hp⟩

theorem vertex_model :
    0<realDensity (0,Real.pi/8) ∧
    (density (ofReal (0,Real.pi/8))).im=0 ∧
    realDenominator (0,Real.pi/8)=ThinPartVertexChartConstants.cA ∧
    ∃ r : ℝ,0<r ∧ ∀ p∈Metric.ball ((0,Real.pi/8) : Plane) r,0<realDensity p := by
  have hc : Real.cos (Real.pi/8)≠0 := ne_of_gt (Real.cos_pos_of_mem_Ioo
    ⟨by linarith [Real.pi_pos],by linarith [Real.pi_pos]⟩)
  refine ⟨?_,?_,realDenominator_vertex _,positive_vertex_neighborhood _ hc⟩
  · rw [realDensity_vertex];exact poleDensity_pos
  · rw [density_ofReal];rfl

end Bolza.ThinPartVertexRealDensity
