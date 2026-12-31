/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.Ac0060KyNineIntegrands
import Bolza.KYBall.KYNativeZEllipseDensityAnalytic

/-! The n2 field product is holomorphic under the same branch guards
as the density. It needs no translated trial or coframe derivatives. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.Ac0060KyNineIntegrands.Analytic

open Complex Set
open KYBall.KYNativeZEllipseDisk (radicand branchC diskC branch_analyticOnNhd disk_analyticOnNhd)
open KYBall.KYInverseSchwarzRows (lowerEuler)

private theorem lower_analytic {w : ℂ} (hw : w.re < 1) : AnalyticAt ℂ lowerEuler w :=
  ThinPartVertexEulerIntegral.euler_analytic_halfplane (1 / 8) (1 / 4) (7 / 8)
    (by norm_num) (by norm_num) (by norm_num) w hw

private theorem lower_nonzero {w : ℂ} (hw : w.re < 1) : lowerEuler w ≠ 0 :=
  Complex.ne_zero_of_re_pos (NativeChamberSchwarzEulerNonzero.euler_re_pos (1 / 8) (1 / 4) (7 / 8)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) w hw)

/-- Specialize to `(Q,T) = (id,const t)` and `(const q,id)` for the
two quadrature slices. The existing density guards also suffice for n2. -/
theorem n2C_analytic {s : Set ℂ} {Q T : ℂ → ℂ} {C : ℝ} (hC : 0 < C)
    (hQ : AnalyticOnNhd ℂ Q s) (hT : AnalyticOnNhd ℂ T s)
    (hRad : ∀ z ∈ s, 0 < (radicand (Q z) (T z)).re)
    (hA : ∀ z ∈ s, 0 < (1 + I * T z).re)
    (hB : ∀ z ∈ s, 0 < (1 - I * T z).re)
    (hW : ∀ z ∈ s, (branchC (Q z) (T z) ^ 4).re < 1)
    (hWs : ∀ z ∈ s, (branchC (Q z) (-T z) ^ 4).re < 1)
    (hX : ∀ z ∈ s, ‖diskC C (Q z) (T z) * diskC C (Q z) (-T z)‖ < 1) :
    AnalyticOnNhd ℂ (fun z => n2C C (Q z) (T z)) s := by
  have hTs : AnalyticOnNhd ℂ (fun z => -T z) s := fun z hz => (hT z hz).neg
  have hRadS : ∀ z ∈ s, 0 < (radicand (Q z) (-T z)).re := by
    simpa only [radicand, neg_sq] using hRad
  have hBs : ∀ z ∈ s, 0 < (1 + I * -T z).re := by
    simpa only [mul_neg, ← sub_eq_add_neg] using hB
  have hD := KYBall.KYNativeZEllipseDensityAnalytic.density_analytic hC hQ hT hRad hA hB hW hWs hX
  intro z hz
  have hb := branch_analyticOnNhd hQ hT hRad z hz
  have hbs := branch_analyticOnNhd hQ hTs hRadS z hz
  let W : ℂ → ℂ := fun w => branchC (Q w) (T w) ^ 4
  let Ws : ℂ → ℂ := fun w => branchC (Q w) (-T w) ^ 4
  have hWₐ : AnalyticAt ℂ W z := hb.pow 4
  have hWsₐ : AnalyticAt ℂ Ws z := hbs.pow 4
  have hLower : AnalyticAt ℂ lowerEuler (W z) := lower_analytic (hW z hz)
  have hLowerS : AnalyticAt ℂ lowerEuler (Ws z) := lower_analytic (hWs z hz)
  have hE : AnalyticAt ℂ (lowerEuler ∘ W) z :=
    AnalyticAt.comp (f := W) (g := lowerEuler) (x := z) hLower hWₐ
  have hEs : AnalyticAt ℂ (lowerEuler ∘ Ws) z :=
    AnalyticAt.comp (f := Ws) (g := lowerEuler) (x := z) hLowerS hWsₐ
  have hd := disk_analyticOnNhd hC hQ hT hRad hA hW (fun u hu => lower_nonzero (hW u hu)) z hz
  have hds := disk_analyticOnNhd hC hQ hTs hRadS hBs hWs (fun u hu => lower_nonzero (hWs u hu)) z hz
  have hF : AnalyticAt ℂ (fun w => fieldFactor C (Q w) (T w)) z :=
    ((analyticAt_const.sub (hd.mul hds)).pow 2).mul (hE.pow 4)
  have hFs : AnalyticAt ℂ (fun w => fieldFactor C (Q w) (-T w)) z := by
    simp only [fieldFactor, neg_neg]
    exact ((analyticAt_const.sub (hds.mul hd)).pow 2).mul (hEs.pow 4)
  unfold n2C
  exact ((hD z hz).mul (((analyticAt_const.mul hF).mul hFs).mul
    ((analyticAt_const.add (hb.mul hbs)).pow 2))).div_const

end Bolza.Ac0060KyNineIntegrands.Analytic
