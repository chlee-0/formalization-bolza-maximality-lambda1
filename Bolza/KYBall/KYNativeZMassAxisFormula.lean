/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.KYNativeZMassComplexTrial

/-! Denominator identities for the paired translated trial.
The factorization matches the interval evaluator on the X and Y axes. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.KYBall.KYNativeZMassAxisFormula

open KYNativeZMassComplexTrial (radial klein)

def translate (v g : ℂ) : ℂ := (g - v) / (1 - v * g)

def denominator (v g w : ℂ) : ℂ :=
  (1 + v ^ 2) * (1 + g * w) - 2 * v * (g + w)

theorem one_add_product {v g w : ℂ} (hg : 1 - v * g ≠ 0) (hw : 1 - v * w ≠ 0) :
    1 + translate v g * translate v w = denominator v g w / ((1 - v * g) * (1 - v * w)) := by
  rw [translate, translate, div_mul_div_comm]
  have h := mul_ne_zero hg hw
  apply (eq_div_iff h).2
  rw [add_mul, one_mul, div_mul_cancel₀ _ h]
  unfold denominator
  ring

private theorem one_sub_product {v g w : ℂ} (hg : 1 - v * g ≠ 0) (hw : 1 - v * w ≠ 0) :
    1 - translate v g * translate v w =
      ((1 - v ^ 2) * (1 - g * w)) / ((1 - v * g) * (1 - v * w)) := by
  rw [translate, translate, div_mul_div_comm]
  have h := mul_ne_zero hg hw
  apply (eq_div_iff h).2
  rw [sub_mul, one_mul, div_mul_cancel₀ _ h]
  ring

theorem radial_translated {v g w : ℂ} (hg : 1 - v * g ≠ 0) (hw : 1 - v * w ≠ 0)
    (hD : denominator v g w ≠ 0) :
    radial (translate v g) (translate v w) = (1 - v ^ 2) * (1 - g * w) / denominator v g w := by
  rw [radial, one_add_product hg hw, one_sub_product hg hw]
  apply (div_eq_div_iff (div_ne_zero hD (mul_ne_zero hg hw)) hD).mpr
  rw [div_mul_eq_mul_div, mul_div_assoc]

theorem klein_translated {v g w : ℂ} (hg : 1 - v * g ≠ 0) (hw : 1 - v * w ≠ 0)
    (hD : denominator v g w ≠ 0) :
    klein (translate v g) (translate v w) = 2 * (g - v) * (1 - v * w) / denominator v g w := by
  rw [klein, one_add_product hg hw]
  apply (div_eq_div_iff (div_ne_zero hD (mul_ne_zero hg hw)) hD).mpr
  unfold translate
  field_simp [hg, hw] <;> ring

end Bolza.KYBall.KYNativeZMassAxisFormula

#print axioms Bolza.KYBall.KYNativeZMassAxisFormula.one_add_product
#print axioms Bolza.KYBall.KYNativeZMassAxisFormula.radial_translated
#print axioms Bolza.KYBall.KYNativeZMassAxisFormula.klein_translated
