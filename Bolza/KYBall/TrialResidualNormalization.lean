/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.Reference

/-! Convert the unnormalized native moment inequality to the residual
premise of the unit-mass KY trial. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Bolza.KYBall.TrialResidualNormalization

open MeasureTheory WPNativeBolzaEvaluation
open scoped InnerProductSpace

variable {G : Geometry} {A : ThinPartAmbientL2.Cover G.group G.disjoint}

local notation "M" => Reference.mass G A
local notation "D" => Reference.energy G A
local notation "val" => Reference.value G A
local notation "μ" => BolzaSpectralInput.nativeVolume G

/-- The unnormalized load and its squared norm relative to trial mass
give a unit-mass trial and an operator residual on the same space. -/
theorem normalize (u : Reference.H1 G A) (F : Lp ℝ 2 μ)
    (hm : 0 < M u u) (hload : ∀ t, D u t = inner ℝ F (val t))
    (hbound : ‖F - (3.83888726 : ℝ) • val u‖ ^ 2 ≤ (23 / 10 ^ 16 : ℝ) * M u u) :
    let c := (Real.sqrt (M u u))⁻¹
    let h := c • u
    let r := c • (F - (3.83888726 : ℝ) • val u)
    M h h = 1 ∧ ‖r‖ ^ 2 ≤ (23 / 10 ^ 16 : ℝ) ∧
      ∀ t, D h t - (3.83888726 : ℝ) * M h t = inner ℝ r (val t) := by
  let c := (Real.sqrt (M u u))⁻¹
  let w := F - (3.83888726 : ℝ) • val u
  have hc : 0 ≤ c := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hunit : c ^ 2 * M u u = 1 := by
    dsimp only [c]
    rw [inv_pow, Real.sq_sqrt hm.le, inv_mul_cancel₀ hm.ne']
  change M (c • u) (c • u) = 1 ∧ ‖c • w‖ ^ 2 ≤ (23 / 10 ^ 16 : ℝ) ∧ _
  refine ⟨?_, ?_, ?_⟩
  · simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
    linear_combination hunit
  · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hc, mul_pow]
    calc
      _ ≤ c ^ 2 * ((23 / 10 ^ 16 : ℝ) * M u u) :=
        mul_le_mul_of_nonneg_left hbound (sq_nonneg c)
      _ = (23 / 10 ^ 16 : ℝ) * (c ^ 2 * M u u) := by ring
      _ = _ := by rw [hunit, mul_one]
  · intro t
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, w, inner_sub_left, real_inner_smul_left]
    rw [hload t]
    change c * inner ℝ F (val t) - (3.83888726 : ℝ) * (c * inner ℝ (val u) (val t)) = _
    ring

end Bolza.KYBall.TrialResidualNormalization

#print axioms Bolza.KYBall.TrialResidualNormalization.normalize
