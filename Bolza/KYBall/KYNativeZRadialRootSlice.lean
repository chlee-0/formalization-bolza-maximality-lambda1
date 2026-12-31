/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Batteries.Tactic.OpenPrivate
import Bolza.KYBall.KYNativeZMassAnalytic
import Bolza.KYBall.KYNativeZRadialHalfPlane
import Bolza.ThinPartEllipseCorrection

/-! Transfer the product and shift bounds before taking the principal radial root. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.KYBall.KYNativeZRadialRootSlice

open Complex Set
open ThinPartEllipseDomain (ellipse)
open ThinPartEllipseCorrection (frontier_bound)
open KYNativeZEllipseDisk (root)
open KYNativeZMassComplexTrial (radial)
open KYNativeZMassAnalytic (shift)
open private translate from Bolza.KYBall.KYNativeZMassSum
open private axisParameter factor_denominator translateDen_ne_zero from Bolza.KYBall.KYNativeZMassAnalytic

theorem principalRoot_of_frontier {r χ X E : ℝ} {x e : ℂ → ℂ}
    (hr : 1 < r) (hχ : 0 < χ) (hBudget : X + E < 1)
    (hx : AnalyticOnNhd ℂ x (ellipse 0 1 r)) (he : AnalyticOnNhd ℂ e (ellipse 0 1 r))
    (hX : ∀ p ∈ frontier (ellipse 0 1 r), ‖x p‖ ≤ X)
    (hE : ∀ p ∈ frontier (ellipse 0 1 r), ‖e p‖ ≤ E) :
    AnalyticOnNhd ℂ (fun u => root (((χ : ℂ) * (1 - x u)) / (1 + x u - e u)))
      (ellipse 0 1 r) := by
  intro p hp
  apply KYNativeZRadialHalfPlane.principalRoot_analyticAt hχ (hx p hp) (he p hp)
  exact (add_le_add (frontier_bound x 0 1 r X zero_lt_one hr hx hX p hp)
    (frontier_bound e 0 1 r E zero_lt_one hr he hE p hp)).trans_lt hBudget

/-- The guarded quotient is the radial factor of the actual translated trial. -/
theorem translated_radial_re_pos {z w : ℂ} (hz : ‖z‖ < 1) (hw : ‖w‖ < 1)
    (h : ‖z * w‖ + ‖shift z w‖ < 1) :
    0 < (radial (translate z) (translate w)).re := by
  have hS : (Real.sqrt 2 : ℂ) ≠ 0 := by
    exact_mod_cast Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2)
  have hχ : 0 < Real.sqrt 2 - 1 := sub_pos.mpr (Real.lt_sqrt_of_sq_lt (by norm_num))
  have hRe := KYNativeZRadialHalfPlane.radial_re_pos hχ h
  have hDen : 1 + z * w - shift z w ≠ 0 := by
    intro he
    simp [he] at hRe
  have hD : KYNativeZMassAxisFormula.denominator axisParameter z w ≠ 0 := by
    rw [factor_denominator]
    exact mul_ne_zero hS hDen
  have hScale : 1 - axisParameter ^ 2 =
      (Real.sqrt 2 : ℂ) * ((Real.sqrt 2 - 1 : ℝ) : ℂ) := by
    have hs : 1 ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le (by norm_num)
    have hReal : 1 - Real.sqrt (Real.sqrt 2 - 1) ^ 2 =
        Real.sqrt 2 * (Real.sqrt 2 - 1) := by
      rw [Real.sq_sqrt (sub_nonneg.mpr hs), mul_sub, mul_one, ← pow_two,
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      ring
    unfold axisParameter
    exact_mod_cast hReal
  change 0 < (radial (KYNativeZMassAxisFormula.translate axisParameter z)
    (KYNativeZMassAxisFormula.translate axisParameter w)).re
  rw [KYNativeZMassAxisFormula.radial_translated (translateDen_ne_zero hz)
    (translateDen_ne_zero hw) hD, hScale, factor_denominator]
  have he : (Real.sqrt 2 : ℂ) * ((Real.sqrt 2 - 1 : ℝ) : ℂ) * (1 - z * w) /
      ((Real.sqrt 2 : ℂ) * (1 + z * w - shift z w)) =
      ((Real.sqrt 2 - 1 : ℝ) : ℂ) * (1 - z * w) / (1 + z * w - shift z w) := by
    field_simp
    <;> ring
  rw [he]
  exact hRe

end Bolza.KYBall.KYNativeZRadialRootSlice

#print axioms Bolza.KYBall.KYNativeZRadialRootSlice.principalRoot_of_frontier

#print axioms Bolza.KYBall.KYNativeZRadialRootSlice.translated_radial_re_pos
