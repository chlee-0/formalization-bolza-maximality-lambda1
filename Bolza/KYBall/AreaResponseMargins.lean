/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.FirstEnclosureClose
import Bolza.KYBall.Margins

namespace Bolza.KYBall.AreaResponseMargins

open WPNativeBolzaEvaluation

/-- The spectral enclosure supplies a uniform positive curvature coefficient
and the (1.73) upper bound for the response operator. -/
theorem bounds (G : Geometry) (A : ThinPartAmbientL2.Cover G.group G.disjoint)
    {k : ℝ} (hk : 0 ≤ k) (hk' : k ≤ 0.161) :
    let b := (1 - k) * BolzaSpectralInput.lambdaB G A / (2 * (1 + k))
    0 < b ∧ 1 + 1 / b ≤ 1.73 ∧ (0.974 : ℝ) < 1 - k ^ 2 := by
  dsimp only
  let l := BolzaSpectralInput.lambdaB G A
  have hl : 0 < l := FirstEnclosureClose.first_pos G A
  have hd : 0 < 2 * (1 + k) := by linarith only [hk]
  have hb : 0 < (1 - k) * l / (2 * (1 + k)) :=
    div_pos (mul_pos (by linarith only [hk']) hl) hd
  have hmono : (1 - (0.161 : ℝ)) * l / (2 * (1 + 0.161)) ≤
      (1 - k) * l / (2 * (1 + k)) := by
    apply div_le_div₀
    · exact mul_nonneg (by linarith only [hk']) hl.le
    · exact mul_le_mul_of_nonneg_right (by linarith only [hk']) hl.le
    · exact hd
    · linarith only [hk']
  have hb0 : 0 < (1 - (0.161 : ℝ)) * l / (2 * (1 + 0.161)) :=
    div_pos (mul_pos (by norm_num) hl) (by norm_num)
  have hdiv := (inv_le_inv₀ hb hb0).mpr hmono
  have hnum := (Margins.spectral_margins G A).2.2.2.2.1
  have hk2 : k ^ 2 ≤ (0.161 : ℝ) ^ 2 := pow_le_pow_left₀ hk hk' 2
  refine ⟨hb, ?_, by linarith only [hk2]⟩
  simp only [one_div] at hnum ⊢
  exact (add_le_add_right hdiv 1).trans hnum

end Bolza.KYBall.AreaResponseMargins

#print axioms Bolza.KYBall.AreaResponseMargins.bounds
