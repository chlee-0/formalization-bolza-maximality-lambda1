/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Batteries.Tactic.OpenPrivate
import Bolza.KYBall.KYNativeZDerivativeAnalytic
import Bolza.KYBall.KYNativeZDerivativeTrace
import Bolza.KYBall.KYNativeZRadialRootSlice

/-! Analyticity of the four signed row expressions from the common column guards. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.KYBall.KYNativeZDerivativeRowAnalytic

open Complex KYNativeZDerivativeRows
open KYNativeZDerivativeAnalytic (trial_factors_analyticAt column_value_analyticAt column_square_analyticAt)
open KYNativeZMassAnalytic (shift)
open KYNativeZMassComplexTrial (radial)
open KYNativeZMassComplex (turnPartner)
open private translate turn from Bolza.KYBall.KYNativeZMassSum
open private axisParameter factor_denominator translateDen_ne_zero one_add_ne_zero_of_norm_lt
  turn_product turnPartner_norm from Bolza.KYBall.KYNativeZMassAnalytic

structure AnalyticColumn (g : ℂ → Column) (p : ℂ) : Prop where
  square : AnalyticAt ℂ (fun u => (g u).square) p
  squares : AnalyticAt ℂ (fun u => (g u).squares) p
  value : AnalyticAt ℂ (fun u => (g u).value) p
  values : AnalyticAt ℂ (fun u => (g u).values) p
  gradient : AnalyticAt ℂ (fun u => (g u).gradient) p

set_option maxHeartbeats 2000000 in
private theorem column_analytic {f g v vs : ℂ → ℂ} {p : ℂ}
    (hf : AnalyticAt ℂ f p) (hg : AnalyticAt ℂ g p)
    (hv : AnalyticAt ℂ v p) (hvs : AnalyticAt ℂ vs p)
    (hD : 1 + f p * g p ≠ 0) (hR : 0 < (radial (f p) (g p)).re) :
    AnalyticColumn (fun u => ⟨f u, g u, v u, vs u⟩) p := by
  have hDs : 1 + g p * f p ≠ 0 := by simpa only [mul_comm (g p) (f p)] using hD
  have hRs : 0 < (radial (g p) (f p)).re := by rwa [KYNativeZDerivativeRows.radial_swap]
  have hr := trial_factors_analyticAt hf hg hD
  have hrs := trial_factors_analyticAt hg hf hDs
  refine ⟨column_square_analyticAt hf hg hv hD, ?_,
    column_value_analyticAt hf hg hv hD hR, ?_, (hr.1.mul hr.2.2).mul hrs.2.2⟩
  · simpa only [Column.squares, Column.square, Column.deriv, Column.derivs,
      KYNativeZDerivativeRows.radial_swap (g _) (f _), KYNativeZDerivativeRows.trialPoly_swap (g _) (f _)] using
      column_square_analyticAt hg hf hvs hDs
  · simpa only [Column.values, Column.value, Column.deriv, Column.derivs,
      KYNativeZDerivativeRows.radial_swap (g _) (f _)] using
      column_value_analyticAt hg hf hvs hDs hRs

private theorem translated_columns {f g : ℂ → ℂ} {p : ℂ}
    (hf : AnalyticAt ℂ f p) (hg : AnalyticAt ℂ g p)
    (hfN : ‖f p‖ < 1) (hgN : ‖g p‖ < 1)
    (hShift : ‖f p * g p‖ + ‖shift (f p) (g p)‖ < 1) {a b : ℂ} :
    AnalyticColumn (fun u => ⟨translate (f u), translate (g u),
      a * translatePhase (f u) (g u), b * translatePhase (g u) (f u)⟩) p := by
  have hfDen := translateDen_ne_zero hfN
  have hgDen := translateDen_ne_zero hgN
  have hdF : AnalyticAt ℂ (fun u => 1 - axisParameter * f u) p :=
    analyticAt_const.sub (analyticAt_const.mul hf)
  have hdG : AnalyticAt ℂ (fun u => 1 - axisParameter * g u) p :=
    analyticAt_const.sub (analyticAt_const.mul hg)
  have htF : AnalyticAt ℂ (fun u => translate (f u)) p :=
    (hf.sub analyticAt_const).div hdF hfDen
  have htG : AnalyticAt ℂ (fun u => translate (g u)) p :=
    (hg.sub analyticAt_const).div hdG hgDen
  have hpF : AnalyticAt ℂ (fun u => translatePhase (f u) (g u)) p := hdG.div hdF hfDen
  have hpG : AnalyticAt ℂ (fun u => translatePhase (g u) (f u)) p := hdF.div hdG hgDen
  have hDiff : ‖f p * g p - shift (f p) (g p)‖ < 1 := by
    rw [sub_eq_add_neg]
    exact (norm_add_le _ _).trans_lt (by simpa only [norm_neg] using hShift)
  have hD : KYNativeZMassAxisFormula.denominator axisParameter (f p) (g p) ≠ 0 := by
    rw [factor_denominator, add_sub_assoc]
    exact mul_ne_zero (ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num)))
      (one_add_ne_zero_of_norm_lt hDiff)
  have hDen : 1 + translate (f p) * translate (g p) ≠ 0 := by
    change 1 + KYNativeZMassAxisFormula.translate axisParameter (f p) *
      KYNativeZMassAxisFormula.translate axisParameter (g p) ≠ 0
    rw [KYNativeZMassAxisFormula.one_add_product hfDen hgDen]
    exact div_ne_zero hD (mul_ne_zero hfDen hgDen)
  exact column_analytic htF htG (analyticAt_const.mul hpF) (analyticAt_const.mul hpG)
    hDen (KYNativeZRadialRootSlice.translated_radial_re_pos hfN hgN hShift)

theorem actual_columns {f g : ℂ → ℂ} {p : ℂ}
    (hf : AnalyticAt ℂ f p) (hg : AnalyticAt ℂ g p)
    (hfN : ‖f p‖ < 1) (hgN : ‖g p‖ < 1) (hgProd : ‖f p * g p‖ < 1)
    (hX : ‖f p * g p‖ + ‖shift (f p) (g p)‖ < 1)
    (hY : ‖f p * g p‖ + ‖shift (turn (f p)) (turnPartner (g p))‖ < 1) :
    AnalyticColumn (fun u => columnX (f u) (g u)) p ∧
    AnalyticColumn (fun u => columnY (f u) (g u)) p ∧
    AnalyticColumn (fun u => columnZ (f u) (g u)) p := by
  have hCentral := KYNativeZRadialHalfPlane.radial_re_pos (χ := 1) (e := 0) (by norm_num)
    (by simpa only [norm_zero, add_zero] using hgProd)
  refine ⟨?_, ?_, column_analytic hf hg analyticAt_const analyticAt_const
    (one_add_ne_zero_of_norm_lt hgProd) ?_⟩
  · simpa only [columnX, one_mul] using translated_columns hf hg hfN hgN hX (a := 1) (b := 1)
  · have hF : AnalyticAt ℂ (fun u => turn (f u)) p := analyticAt_const.mul hf
    have hG : AnalyticAt ℂ (fun u => turnPartner (g u)) p := analyticAt_const.mul hg
    have hShift : ‖turn (f p) * turnPartner (g p)‖ + ‖shift (turn (f p)) (turnPartner (g p))‖ < 1 := by
      rwa [turn_product]
    exact translated_columns hF hG ((turn_norm _).trans_lt hfN)
      ((turnPartner_norm _).trans_lt hgN) hShift
  · simpa only [radial, ofReal_one, one_mul, sub_zero] using hCentral

set_option maxHeartbeats 1500000 in
theorem rows_analyticAt {J z w b bs f fs : ℂ → ℂ} {p : ℂ}
    (hJ : AnalyticAt ℂ J p) (hb : AnalyticAt ℂ b p) (hbs : AnalyticAt ℂ bs p)
    (hf : AnalyticAt ℂ f p) (hfs : AnalyticAt ℂ fs p)
    (hX : AnalyticColumn (fun u => columnX (z u) (w u)) p)
    (hY : AnalyticColumn (fun u => columnY (z u) (w u)) p)
    (hZ : AnalyticColumn (fun u => columnZ (z u) (w u)) p) :
    AnalyticAt ℂ (fun u => sgC (J u) (z u) (w u) (b u) (bs u) (f u) (fs u)) p ∧
    AnalyticAt ℂ (fun u => ru2C (J u) (z u) (w u)) p ∧
    AnalyticAt ℂ (fun u => q1C (J u) (z u) (w u) (b u) (bs u) (f u) (fs u)) p ∧
    AnalyticAt ℂ (fun u => alphaC (J u) (z u) (w u) (b u) (bs u) (f u) (fs u)) p := by
  let ⟨x, xs, a, aS, gX⟩ := hX
  let ⟨y, ys, d, dS, gY⟩ := hY
  let ⟨v, vs, e, eS, gZ⟩ := hZ
  have hE : AnalyticAt ℂ (fun u => fieldSquare (b u) (bs u) (f u) (fs u)) p :=
    ((analyticAt_const.mul hf).mul hfs).mul ((analyticAt_const.add (hb.mul hbs)).pow 2)
  have hFX : AnalyticAt ℂ (fun u => fieldX (bs u) (fs u)) p :=
    hfs.mul ((hbs.pow 2).sub analyticAt_const)
  have hFXs : AnalyticAt ℂ (fun u => fieldXs (b u) (f u)) p :=
    hf.mul ((hb.pow 2).sub analyticAt_const)
  have hFY : AnalyticAt ℂ (fun u => fieldY (bs u) (fs u)) p :=
    (analyticAt_const.mul hfs).mul (analyticAt_const.add (hbs.pow 2))
  have hFYs : AnalyticAt ℂ (fun u => fieldYs (b u) (f u)) p :=
    ((analyticAt_const.mul hf).mul (analyticAt_const.add (hb.pow 2))).neg
  have hFZ : AnalyticAt ℂ (fun u => fieldZ (bs u) (fs u)) p :=
    (analyticAt_const.mul hfs).mul hbs
  have hFZs : AnalyticAt ℂ (fun u => fieldZs (b u) (f u)) p :=
    (analyticAt_const.mul hf).mul hb
  refine ⟨(hJ.mul hE).mul ((gX.add gY).add gZ), ?_, ?_, ?_⟩
  · exact (hJ.mul ((((y.sub v).mul (ys.sub vs)).add ((v.sub x).mul (vs.sub xs))).add
      ((x.sub y).mul (xs.sub ys)))).div_const
  · have h₁ := ((hFX.mul a).mul (y.sub v)).add ((hFXs.mul aS).mul (ys.sub vs))
    have h₂ := ((hFY.mul d).mul (v.sub x)).add ((hFYs.mul dS).mul (vs.sub xs))
    have h₃ := ((hFZ.mul e).mul (x.sub y)).add ((hFZs.mul eS).mul (xs.sub ys))
    exact (hJ.mul ((h₁.add h₂).add h₃)).div_const
  · have h₁ := ((hFZ.mul a).mul d).sub ((hFZs.mul aS).mul dS)
    have h₂ := ((hFX.mul d).mul e).sub ((hFXs.mul dS).mul eS)
    have h₃ := ((hFY.mul e).mul a).sub ((hFYs.mul eS).mul aS)
    exact (hJ.mul ((h₁.add h₂).add h₃)).div_const

end Bolza.KYBall.KYNativeZDerivativeRowAnalytic

#print axioms Bolza.KYBall.KYNativeZDerivativeRowAnalytic.actual_columns
#print axioms Bolza.KYBall.KYNativeZDerivativeRowAnalytic.rows_analyticAt
