/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Mathlib.Topology.Compactification.OnePoint.Sphere
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BolzaFN.C7Theta.SlitStereographicBall

open Set Metric Topology

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

set_option backward.isDefEq.respectTransparency false in
private theorem finite_value {v : V} (hv : ‖v‖ = 1) (w : (ℝ ∙ v)ᗮ) :
    (onePointHyperplaneHomeoUnitSphere hv (w : OnePoint ((ℝ ∙ v)ᗮ))).val =
      stereoInvFunAux v w.val := rfl

private theorem inner_finite_value {v : V} (hv : ‖v‖ = 1)
    (n w : (ℝ ∙ v)ᗮ) :
    inner ℝ n.val (onePointHyperplaneHomeoUnitSphere hv (w : OnePoint ((ℝ ∙ v)ᗮ))).val =
      4 * inner ℝ n w / (‖w‖ ^ 2 + 4) := by
  have hn := Submodule.mem_orthogonal_singleton_iff_inner_left.mp n.property
  rw [finite_value, stereoInvFunAux_apply, real_inner_smul_right, inner_add_right,
    real_inner_smul_right, real_inner_smul_right, hn, mul_zero, add_zero]
  change (‖w‖ ^ 2 + 4)⁻¹ * (4 * inner ℝ n w) = _
  exact (mul_comm _ _).trans (div_eq_mul_inv _ _).symm

private theorem complete_square {v : V} (n w : (ℝ ∙ v)ᗮ) {d : ℝ} (hd : 0 < d) :
    d * ((2 / d) ^ 2 * ‖n‖ ^ 2 - 4 - ‖w - (2 / d) • n‖ ^ 2) =
      4 * inner ℝ n w - d * (‖w‖ ^ 2 + 4) := by
  rw [norm_sub_sq_real, real_inner_smul_right, norm_smul_of_nonneg (div_nonneg (by norm_num) hd.le),
    real_inner_comm w n]
  field_simp [hd.ne'] <;> ring

/-- A spherical cap with positive height and normal orthogonal to the
projection pole is a closed ball in stereographic coordinates. -/
theorem cap_iff_closedBall {v : V} (hv : ‖v‖ = 1) (n w : (ℝ ∙ v)ᗮ)
    {d : ℝ} (hd : 0 < d) (hRadius : 0 ≤ (2 / d) ^ 2 * ‖n‖ ^ 2 - 4) :
    d ≤ inner ℝ n.val (onePointHyperplaneHomeoUnitSphere hv (w : OnePoint ((ℝ ∙ v)ᗮ))).val ↔
      w ∈ closedBall ((2 / d) • n) (Real.sqrt ((2 / d) ^ 2 * ‖n‖ ^ 2 - 4)) := by
  have hden : 0 < ‖w‖ ^ 2 + 4 := by positivity
  rw [inner_finite_value hv n w, le_div_iff₀ hden, mem_closedBall, dist_eq_norm,
    ← sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _), Real.sq_sqrt hRadius]
  calc
    d * (‖w‖ ^ 2 + 4) ≤ 4 * inner ℝ n w ↔
        0 ≤ 4 * inner ℝ n w - d * (‖w‖ ^ 2 + 4) := sub_nonneg.symm
    _ ↔ 0 ≤ d * ((2 / d) ^ 2 * ‖n‖ ^ 2 - 4 - ‖w - (2 / d) • n‖ ^ 2) := by
      rw [complete_square n w hd]
    _ ↔ _ := (mul_nonneg_iff_of_pos_left hd).trans sub_nonneg

end Bolza.PaperSkeleton.BolzaFN.C7Theta.SlitStereographicBall
