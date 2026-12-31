/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Constructions
import Mathlib.Topology.Algebra.GroupWithZero

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.G4AmbientBridgePolar

open Set Metric Topology

abbrev PuncturedPlane := ↥(({0} : Set ℂ)ᶜ)

private def angleChart : UnitAddCircle ≃ₜ Circle :=
  AddCircle.homeomorphCircle (one_ne_zero (α := ℝ))

private theorem punctured_ne_zero (z : PuncturedPlane) : z.val ≠ 0 := by
  simpa only [mem_compl_iff, mem_singleton_iff] using z.property

private def direction (z : PuncturedPlane) : Circle :=
  ⟨‖z.val‖⁻¹ • z.val, by
    have hz : z.val ≠ 0 := punctured_ne_zero z
    exact mem_sphere_zero_iff_norm.mpr (by
      rw [norm_smul_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)])⟩

private theorem continuous_direction : Continuous direction := by
  exact ((continuous_subtypeVal.norm.inv₀
    (fun z : PuncturedPlane => norm_ne_zero_iff.mpr (punctured_ne_zero z))).smul continuous_subtypeVal).subtype_mk _

private def forward (p : ℝ × UnitAddCircle) : PuncturedPlane :=
  ⟨Real.exp p.1 • (angleChart p.2).val, by
    change Real.exp p.1 • (angleChart p.2).val ≠ 0
    intro h
    have he := congrArg (fun z : ℂ => ‖z‖) h
    rw [norm_smul_of_nonneg (Real.exp_pos _).le, Circle.norm_coe, mul_one, norm_zero] at he
    exact (Real.exp_pos _).ne' he⟩

private theorem forward_norm (p : ℝ × UnitAddCircle) : ‖(forward p).val‖ = Real.exp p.1 := by
  change ‖Real.exp p.1 • (angleChart p.2).val‖ = _
  rw [norm_smul_of_nonneg (Real.exp_pos _).le, Circle.norm_coe, mul_one]

/-- Logarithmic polar coordinates identify the full cyclic cylinder with
the punctured plane and send its core to the unit circle. -/
@[no_expose] def polar : (ℝ × UnitAddCircle) ≃ₜ PuncturedPlane where
  toFun := forward
  invFun z := (Real.log ‖z.val‖, angleChart.symm (direction z))
  left_inv p := by
    apply Prod.ext
    · change Real.log ‖(forward p).val‖ = p.1
      rw [forward_norm, Real.log_exp]
    · change angleChart.symm (direction (forward p)) = p.2
      apply angleChart.injective
      rw [angleChart.apply_symm_apply]
      apply Subtype.ext
      change ‖(forward p).val‖⁻¹ • (Real.exp p.1 • (angleChart p.2).val) = _
      rw [forward_norm, smul_smul, inv_mul_cancel₀ (Real.exp_pos _).ne', one_smul]
  right_inv z := by
    apply Subtype.ext
    change Real.exp (Real.log ‖z.val‖) •
      (angleChart (angleChart.symm (direction z))).val = z.val
    rw [Real.exp_log (norm_pos_iff.mpr (punctured_ne_zero z)), angleChart.apply_symm_apply]
    change ‖z.val‖ • (‖z.val‖⁻¹ • z.val) = z.val
    rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr (punctured_ne_zero z)), one_smul]
  continuous_toFun :=
    ((Real.continuous_exp.comp continuous_fst).smul
      (continuous_subtypeVal.comp (angleChart.continuous.comp continuous_snd))).subtype_mk _
  continuous_invFun :=
    (continuous_subtypeVal.norm.log (fun z : PuncturedPlane => norm_ne_zero_iff.mpr (punctured_ne_zero z))).prodMk
      (angleChart.symm.continuous.comp continuous_direction)

theorem polar_norm (p : ℝ × UnitAddCircle) : ‖(polar p).val‖ = Real.exp p.1 := by
  unfold polar
  exact forward_norm p

theorem polar_core :
    (Subtype.val ∘ polar) '' ({0} ×ˢ (univ : Set UnitAddCircle)) = sphere (0 : ℂ) 1 := by
  apply Subset.antisymm
  · rintro _ ⟨⟨r, θ⟩, hr, rfl⟩
    have he : r = 0 := hr.1
    exact mem_sphere_zero_iff_norm.mpr (by rw [Function.comp_apply, polar_norm, he, Real.exp_zero])
  · intro z hz
    have hnorm := mem_sphere_zero_iff_norm.mp hz
    have hz₀ : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hnorm]; exact one_ne_zero)
    let q : PuncturedPlane := ⟨z, hz₀⟩
    refine ⟨polar.symm q, ⟨?_, mem_univ _⟩, ?_⟩
    · change Real.log ‖z‖ = 0
      rw [hnorm, Real.log_one]
    · exact congrArg Subtype.val (polar.apply_symm_apply q)

end Bolza.G4AmbientBridgePolar
