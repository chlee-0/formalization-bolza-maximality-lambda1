/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartVertexTrialDerivativeBound

/-! Coarse rigorous rational enclosures of the actual Gamma chart constants. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
namespace Bolza.ThinPartVertexGammaBound
open Set Real
open ThinPartVertexChartConstants (cA k3 connectionA)
local notation "S" => Real.sin (Real.pi/8)

/-- Convexity, recurrence and monotonicity of the pinned actual Gamma function. -/
theorem gamma_unit_bounds (x : ℝ) (hx : 0<x) (hx1 : x≤1) :
    1≤Gamma x ∧ Gamma x≤1/x := by
  constructor
  · simpa only [Gamma_one] using
      Gamma_strictAntiOn_Ioc.antitoneOn ⟨hx,hx1⟩ (by norm_num : (1:ℝ)∈Ioc 0 1) hx1
  · have hc := convexOn_Gamma.2 (show (1:ℝ)∈Ioi 0 by norm_num)
      (show (2:ℝ)∈Ioi 0 by norm_num)
      (show 0≤1-x by linarith) hx.le (by ring)
    have he : (1-x)*(1:ℝ)+x*2=x+1 := by ring
    simp only [smul_eq_mul] at hc
    rw [he,Gamma_one,Gamma_two,Gamma_add_one hx.ne'] at hc
    apply (le_div_iff₀ hx).2
    nlinarith

theorem sine_bounds : (1/4:ℝ)≤S ∧ S≤2/5 := by
  refine ⟨ThinPartVertexWholeUnitDenominator.sine_bounds.1.le,?_⟩
  have ht := Real.sin_le (by positivity : (0:ℝ)≤Real.pi/8)
  linarith [Real.pi_lt_d2]

theorem connectionA_formula : connectionA=Gamma (1/2)*Gamma (1/8)/
    (Gamma (7/48)*Gamma (23/48)) := by
  norm_num [ThinPartVertexChartConstants.connectionA,ThinPartVertexChartConstants.c2,
    ThinPartVertexChartConstants.a,ThinPartVertexChartConstants.b,ThinPartVertexChartConstants.c]

theorem connectionA_bounds : (1/16:ℝ)≤connectionA ∧ connectionA≤16 := by
  have h2 := gamma_unit_bounds (1/2) (by norm_num) (by norm_num)
  have h8 := gamma_unit_bounds (1/8) (by norm_num) (by norm_num)
  have h7 := gamma_unit_bounds (7/48) (by norm_num) (by norm_num)
  have h23 := gamma_unit_bounds (23/48) (by norm_num) (by norm_num)
  norm_num at h2 h8 h7 h23
  have hn : (1:ℝ)≤Gamma (1/2)*Gamma (1/8) := by nlinarith [mul_nonneg (by linarith [h2.1] : 0≤Gamma (1/2)-1) (by linarith [h8.1] : 0≤Gamma (1/8)-1)]
  have hu : Gamma (1/2)*Gamma (1/8)≤16 := by
    have h := mul_le_mul h2.2 h8.2 (by linarith [h8.1]) (by norm_num : (0:ℝ)≤2)
    norm_num at h
    exact h
  have hd : (1:ℝ)≤Gamma (7/48)*Gamma (23/48) := by nlinarith [mul_nonneg (by linarith [h7.1] : 0≤Gamma (7/48)-1) (by linarith [h23.1] : 0≤Gamma (23/48)-1)]
  have hv := mul_le_mul h7.2 h23.2 (by linarith [h23.1]) (by norm_num : (0:ℝ)≤48/7)
  rw [connectionA_formula]
  constructor
  · apply (le_div_iff₀ (by linarith : 0<Gamma (7/48)*Gamma (23/48))).2
    linarith
  · apply (div_le_iff₀ (by linarith : 0<Gamma (7/48)*Gamma (23/48))).2
    linarith

/-- Preserve the actual difference of Gamma terms by its derived reflection identity. -/
theorem cA_connection : cA*(1+2*S)=connectionA*(1-2*S) := by
  have hr := ThinPartVertexChartConstants.reflection_ratio
  have hs := ThinPartVertexChartConstants.sine_product
  have hp : 0<sin (π*(7/48))*sin (π*(23/48)) := by rw [hs];linarith [sine_bounds.1]
  have he := (div_eq_div_iff ThinPartVertexChartConstants.connectionA_pos.ne' hp.ne').mp hr
  rw [hs] at he
  dsimp only [ThinPartVertexChartConstants.cA]
  nlinarith

theorem cA_bounds : (1/256:ℝ)≤cA ∧ cA≤16 := by
  have hc := ThinPartVertexChartConstants.cA_pos
  have hA := connectionA_bounds
  have hs := sine_bounds
  have hr : (1/80:ℝ)≤connectionA*(1-2*S) := by
    have h := mul_le_mul hA.1 (by linarith [hs.2] : (1/5:ℝ)≤1-2*S)
      (by norm_num : (0:ℝ)≤1/5) ThinPartVertexChartConstants.connectionA_pos.le
    nlinarith
  have hl : cA*(1+2*S)≤cA*(9/5) := by gcongr;linarith [hs.2]
  constructor
  · nlinarith [cA_connection]
  · have hk := ThinPartVertexChartConstants.k1_neg
    dsimp only [ThinPartVertexChartConstants.cA]
    linarith [hA.2]

theorem reflected_sine_product :
    sin (π*(25/48))*sin (π*(41/48))=1/4+S/2 := by
  rw [show π*(25/48)=π-π*(23/48) by ring,
    show π*(41/48)=π-π*(7/48) by ring,Real.sin_pi_sub,Real.sin_pi_sub,mul_comm]
  exact ThinPartVertexChartConstants.sine_product

theorem k3_formula : k3=
    sqrt ((1/4-S/2)/(1/4+S/2)) *
      (Gamma (1/2)*Gamma (7/8)/(Gamma (17/48)*Gamma (1/48))) := by
  have he : k3=sqrt ((sin (π*(17/48))*sin (π*(1/48)))/
      (sin (π*(25/48))*sin (π*(41/48)))) *
      (Gamma (1/2)*Gamma (7/8)/(Gamma (17/48)*Gamma (1/48))) := by
    norm_num [ThinPartVertexChartConstants.k3,ThinPartVertexChartConstants.a,
      ThinPartVertexChartConstants.b,ThinPartVertexChartConstants.c]
  rw [he,ThinPartVertexGaussEndpoint.second_sine_product,reflected_sine_product]

theorem trig_root_bounds : (1/4:ℝ)≤sqrt ((1/4-S/2)/(1/4+S/2)) ∧
    sqrt ((1/4-S/2)/(1/4+S/2))≤1 := by
  have hs := sine_bounds
  have hd : 0<(1/4:ℝ)+S/2 := by linarith [hs.1]
  have hl : (1/16:ℝ)≤(1/4-S/2)/(1/4+S/2) :=
    (le_div_iff₀ hd).2 (by linarith [hs.2])
  have hu : (1/4-S/2)/(1/4+S/2)≤(1:ℝ) :=
    (div_le_iff₀ hd).2 (by linarith [hs.1])
  have he := Real.sq_sqrt (by linarith : 0≤(1/4-S/2)/(1/4+S/2))
  have hn := Real.sqrt_nonneg ((1/4-S/2)/(1/4+S/2))
  constructor <;> nlinarith

theorem k3_gamma_bounds : (1/256:ℝ)≤Gamma (1/2)*Gamma (7/8)/(Gamma (17/48)*Gamma (1/48)) ∧
    Gamma (1/2)*Gamma (7/8)/(Gamma (17/48)*Gamma (1/48))≤4 := by
  have h2 := gamma_unit_bounds (1/2) (by norm_num) (by norm_num)
  have h7 := gamma_unit_bounds (7/8) (by norm_num) (by norm_num)
  have h17 := gamma_unit_bounds (17/48) (by norm_num) (by norm_num)
  have h1 := gamma_unit_bounds (1/48) (by norm_num) (by norm_num)
  norm_num at h2 h7 h17 h1
  have hn : (1:ℝ)≤Gamma (1/2)*Gamma (7/8) := by nlinarith [mul_nonneg (by linarith [h2.1] : 0≤Gamma (1/2)-1) (by linarith [h7.1] : 0≤Gamma (7/8)-1)]
  have hu := mul_le_mul h2.2 h7.2 (by linarith [h7.1]) (by norm_num : (0:ℝ)≤2)
  have hd : (1:ℝ)≤Gamma (17/48)*Gamma (1/48) := by nlinarith [mul_nonneg (by linarith [h17.1] : 0≤Gamma (17/48)-1) (by linarith [h1.1] : 0≤Gamma (1/48)-1)]
  have hv := mul_le_mul h17.2 h1.2 (by linarith [h1.1]) (by norm_num : (0:ℝ)≤48/17)
  constructor
  · apply (le_div_iff₀ (by linarith : 0<Gamma (17/48)*Gamma (1/48))).2
    linarith
  · apply (div_le_iff₀ (by linarith : 0<Gamma (17/48)*Gamma (1/48))).2
    linarith

theorem k3_bounds : (1/1024:ℝ)≤k3 ∧ k3≤4 := by
  rw [k3_formula]
  constructor
  · have h := mul_le_mul trig_root_bounds.1 k3_gamma_bounds.1 (by norm_num : (0:ℝ)≤1/256)
      (Real.sqrt_nonneg _)
    nlinarith
  · have h := mul_le_mul trig_root_bounds.2 k3_gamma_bounds.2 (by linarith [k3_gamma_bounds.1]) (by norm_num : (0:ℝ)≤1)
    nlinarith

theorem ratio_bounds : (1/(2:ℝ)^20)≤cA^2/k3^2 ∧ cA^2/k3^2≤(2:ℝ)^28 := by
  have hA := cA_bounds
  have hk := k3_bounds
  have hAlo := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1/256) hA.1 2
  have hAhi := pow_le_pow_left₀ ThinPartVertexChartConstants.cA_pos.le hA.2 2
  have hklo := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1/1024) hk.1 2
  have hkhi := pow_le_pow_left₀ ThinPartVertexChartConstants.k3_pos.le hk.2 2
  constructor
  · apply (le_div_iff₀ (sq_pos_of_pos ThinPartVertexChartConstants.k3_pos)).2
    norm_num at *
    nlinarith
  · apply (div_le_iff₀ (sq_pos_of_pos ThinPartVertexChartConstants.k3_pos)).2
    norm_num at *
    nlinarith

theorem inverse_ratio_bounds : (1/(2:ℝ)^28)≤k3^2/cA^2 ∧ k3^2/cA^2≤(2:ℝ)^20 := by
  have hr := ratio_bounds
  have hA := sq_pos_of_pos ThinPartVertexChartConstants.cA_pos
  have hk := sq_pos_of_pos ThinPartVertexChartConstants.k3_pos
  have hl := (le_div_iff₀ hk).mp hr.1
  have hu := (div_le_iff₀ hk).mp hr.2
  constructor
  · apply (le_div_iff₀ hA).2
    norm_num at *
    nlinarith
  · apply (div_le_iff₀ hA).2
    norm_num at *
    nlinarith

/-- The actual density constants are bounded without numerical Gamma evaluation. -/
theorem density_constants : 1152*cA^2/k3^2≤(2:ℝ)^40 ∧
    (2:ℝ)^29*k3^2/cA^2≤(2:ℝ)^49 := by
  have hr := ratio_bounds.2
  have hi := inverse_ratio_bounds.2
  constructor
  · have he : 1152*cA^2/k3^2=1152*(cA^2/k3^2) := by ring
    rw [he]
    norm_num at *
    linarith
  · have he : (2:ℝ)^29*k3^2/cA^2=(2:ℝ)^29*(k3^2/cA^2) := by ring
    rw [he]
    norm_num at *
    linarith

local notation "CP" => ℂ × ℂ
local notation "D" => ThinPartVertexEffectiveEllipse.productDomain
open MeasureTheory

theorem density_bounds (p : CP) (hp : p∈D) :
    ‖(ThinPartVertexHypergeometric.density p)⁻¹‖≤(2:ℝ)^40 ∧
    ‖ThinPartVertexHypergeometric.density p‖≤(2:ℝ)^49 :=
  ⟨(ThinPartVertexInverseDensity.ellipse_inverse_bound p hp).trans density_constants.1,
    (ThinPartVertexResidualBound.ellipse_density_upper p hp).trans density_constants.2⟩

theorem density_lower (p : CP) (hp : p∈D) :
    1/(2:ℝ)^40≤‖ThinPartVertexHypergeometric.density p‖ := by
  have hn := norm_pos_iff.mpr (ThinPartVertexEffectiveEllipse.density_ne p hp)
  have hi := (density_bounds p hp).1
  rw [norm_inv,inv_eq_one_div] at hi
  have ht := (div_le_iff₀ hn).mp hi
  norm_num at *
  linarith

/-- A rational-power budget for the same actual residual; Gamma factors are gone. -/
def budget (sigma : ℂ) (L F : ℝ) : ℝ :=
  (2:ℝ)^41*(L+‖sigma‖*(2:ℝ)^49*F)^2

theorem budget_nonneg (sigma : ℂ) (L F : ℝ) : 0≤budget sigma L F := by
  unfold budget
  positivity

theorem budget_upper (sigma : ℂ) (L F : ℝ) (hL : 0≤L) (hF : 0≤F) :
    ThinPartVertexResidualBound.budget sigma L F≤budget sigma L F := by
  have hr := ratio_bounds.2
  have hU := density_constants.2
  have hV : 4608*cA^2/k3^2≤(2:ℝ)^41 := by
    rw [show 4608*cA^2/k3^2=4608*(cA^2/k3^2) by ring]
    norm_num at *
    linarith
  have hI : L+‖sigma‖*((2:ℝ)^29*k3^2/cA^2)*F≤L+‖sigma‖*(2:ℝ)^49*F := by
    gcongr
  have h0 : 0≤L+‖sigma‖*((2:ℝ)^29*k3^2/cA^2)*F := by positivity
  have hsq := pow_le_pow_left₀ h0 hI 2
  exact mul_le_mul hV hsq (sq_nonneg _) (by positivity)

theorem finite_residual_bound {ι : Type*} (s : Finset ι) (coef : ι → ℂ)
    (a b : ι → ℕ) (c d : ι → Fin 2) (i j k : Fin 3) (sigma : ℂ) :
    ∀ p∈D,‖ThinPartVertexResidualDensity.residual ThinPartVertexHypergeometric.density sigma
      (ThinPartComplexResidual.finiteTrial s coef a b c d i j k) p‖≤
      budget sigma ((2:ℝ)^24*(ThinPartVertexTrialDerivativeBound.firstMajorant s coef a b c d+
        ThinPartVertexTrialDerivativeBound.secondMajorant s coef a b c d))
        (ThinPartVertexTrialValueBound.valueMajorant s coef a b c d) := by
  intro p hp
  apply (ThinPartVertexTrialDerivativeBound.finite_residual_bound s coef a b c d i j k sigma p hp).trans
  apply budget_upper
  · exact mul_nonneg (by positivity) (add_nonneg
      (ThinPartVertexTrialDerivativeBound.majorants_nonneg s coef a b c d).1
      (ThinPartVertexTrialDerivativeBound.majorants_nonneg s coef a b c d).2)
  · exact ThinPartVertexTrialValueBound.valueMajorant_nonneg s coef a b c d

theorem endpoint_correction {ι : Type*} (s : Finset ι) (coef : ι → ℂ)
    (a b : ι → ℕ) (c d : ι → Fin 2) (i j k : Fin 3) (sigma : ℂ)
    (t : ℝ) (ht : |t-Real.pi/4|≤Real.pi/1760) :
    let F := ThinPartVertexResidualDensity.residual ThinPartVertexHypergeometric.density sigma
      (ThinPartComplexResidual.finiteTrial s coef a b c d i j k)
    ‖(∫ x in (-(1/1000:ℝ))..(1/1000:ℝ),∫ y in (0:ℝ)..t,F (x,y))-
      (∫ x in (-(1/1000:ℝ))..(1/1000:ℝ),∫ y in (0:ℝ)..(Real.pi/4),F (x,y))‖≤
      |t-Real.pi/4| *((1/1000:ℝ)-(-(1/1000:ℝ)))*
      budget sigma ((2:ℝ)^24*(ThinPartVertexTrialDerivativeBound.firstMajorant s coef a b c d+
        ThinPartVertexTrialDerivativeBound.secondMajorant s coef a b c d))
        (ThinPartVertexTrialValueBound.valueMajorant s coef a b c d) := by
  apply (ThinPartVertexTrialDerivativeBound.endpoint_correction s coef a b c d i j k sigma t ht).trans
  apply mul_le_mul_of_nonneg_left
  · apply budget_upper
    · exact mul_nonneg (by positivity) (add_nonneg
        (ThinPartVertexTrialDerivativeBound.majorants_nonneg s coef a b c d).1
        (ThinPartVertexTrialDerivativeBound.majorants_nonneg s coef a b c d).2)
    · exact ThinPartVertexTrialValueBound.valueMajorant_nonneg s coef a b c d
  · positivity

/-- The actual nonreal source inherits the purely rational density bounds. -/
theorem nonreal_model :
    let p : CP := (Complex.I/2000,(Real.pi/8:ℂ))
    0<p.1.im ∧ 1/(2:ℝ)^40≤‖ThinPartVertexHypergeometric.density p‖ ∧
      ‖ThinPartVertexHypergeometric.density p‖≤(2:ℝ)^49 := by
  dsimp only
  have hp := ThinPartVertexEffectiveEllipse.nonreal_model
  exact ⟨hp.2.1,density_lower _ hp.1,(density_bounds _ hp.1).2⟩

/-- A nonzero actual branch residual now has a rational numerical upper bound. -/
theorem vertex_model :
    let p := ThinPartComplexVertex.ofReal (0,0)
    let F := fun w : (Fin 3 → ℂ) × (Fin 3 → ℂ) => w.1 2*w.2 2
    ThinPartVertexResidualDensity.residual ThinPartVertexHypergeometric.density 0 F p≠0 ∧
      ‖ThinPartVertexResidualDensity.residual ThinPartVertexHypergeometric.density 0 F p‖≤(2:ℝ)^40 := by
  have h := ThinPartVertexResidualBound.vertex_model
  refine ⟨h.1,h.2.trans ?_⟩
  have hr := ratio_bounds.2
  rw [show 2304*cA^2/k3^2=2304*(cA^2/k3^2) by ring]
  norm_num at *
  linarith

end Bolza.ThinPartVertexGammaBound
