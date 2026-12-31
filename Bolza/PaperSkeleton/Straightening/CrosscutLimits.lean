/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.Asymptotics.Lemmas
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Order.Filter.AtTopBot.Field
public import Mathlib.Topology.Instances.Real.Lemmas

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.Straightening.CrosscutLimits

open Filter Set
open scoped Topology

private theorem periodic_factor {L : ℝ} {Z : ℝ → ℂ}
    (hZ : ∀ t, Z (t + 1) = (Real.exp L : ℂ) * Z t) :
    Function.Periodic (fun t : ℝ => (Real.exp (-(L * t)) : ℂ) * Z t) 1 := by
  intro t
  change (Real.exp (-(L * (t + 1))) : ℂ) * Z (t + 1) = (Real.exp (-(L * t)) : ℂ) * Z t
  have ht : -(L * (t + 1)) + L = -(L * t) := by ring
  rw [hZ, ← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add, ht]

private theorem periodic_bound {Z : ℝ → ℂ} (hZ : Continuous Z)
    (hp : Function.Periodic Z 1) (F : Filter ℝ) :
    IsBoundedUnder (· ≤ ·) F (norm ∘ Z) := by
  have hc := (hp.compact_of_continuous one_ne_zero hZ).image continuous_norm
  obtain ⟨C, hC⟩ := hc.bddAbove
  apply isBoundedUnder_of_eventually_le (a := C)
  exact Eventually.of_forall fun t => hC ⟨Z t, mem_range_self t, rfl⟩

/-- The bounded factor of an equivariant period gives convergence to zero
in the negative direction and convergence of the reciprocal in the positive direction. -/
theorem dilation_limits {L : ℝ} (hL : 0 < L) {Z : ℝ → ℂ}
    (hZ : Continuous Z) (hne : ∀ t, Z t ≠ 0)
    (hperiod : ∀ t, Z (t + 1) = (Real.exp L : ℂ) * Z t) :
    Tendsto Z atBot (𝓝 0) ∧ Tendsto (fun t => (Z t)⁻¹) atTop (𝓝 0) := by
  let P : ℝ → ℂ := fun t => (Real.exp (-(L * t)) : ℂ) * Z t
  have hP : Continuous P := (Complex.continuous_ofReal.comp
    (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg)).mul hZ
  have hPper : Function.Periodic P 1 := periodic_factor hperiod
  have hPne (t : ℝ) : P t ≠ 0 := mul_ne_zero
    (Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _)) (hne t)
  have hrec (t : ℝ) : Z t = Real.exp (L * t) • P t := by
    change Z t = Real.exp (L * t) • ((Real.exp (-(L * t)) : ℂ) * Z t)
    rw [Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add, add_neg_cancel,
      Real.exp_zero, Complex.ofReal_one, one_mul]
  have hri (t : ℝ) : (Z t)⁻¹ = Real.exp (-(L * t)) • (P t)⁻¹ := by
    symm
    rw [Complex.real_smul, ← div_eq_mul_inv, div_eq_iff (hPne t)]
    change (Real.exp (-(L * t)) : ℂ) =
      (Z t)⁻¹ * ((Real.exp (-(L * t)) : ℂ) * Z t)
    rw [mul_left_comm, inv_mul_cancel₀ (hne t), mul_one]
  have he₀ : Tendsto (fun t => Real.exp (L * t)) atBot (𝓝 0) :=
    Real.tendsto_exp_atBot.comp ((tendsto_const_mul_atBot_of_pos hL).mpr tendsto_id)
  have he₁ : Tendsto (fun t => Real.exp (-(L * t))) atTop (𝓝 0) := by
    have hmul : Tendsto (fun t : ℝ => -(L * t)) atTop atBot := by
      simpa only [neg_mul, id_eq] using
        ((tendsto_const_mul_atBot_of_neg (neg_lt_zero.mpr hL)).mpr
          (tendsto_id : Tendsto (fun t : ℝ => t) atTop atTop))
    exact Real.tendsto_exp_atBot.comp hmul
  have hPiper : Function.Periodic (fun t => (P t)⁻¹) 1 := fun t => congrArg Inv.inv (hPper t)
  exact ⟨(NormedField.tendsto_zero_smul_of_tendsto_zero_of_bounded he₀
      (periodic_bound hP hPper atBot)).congr (fun t => (hrec t).symm),
    (NormedField.tendsto_zero_smul_of_tendsto_zero_of_bounded he₁
      (periodic_bound (hP.inv₀ hPne) hPiper atTop)).congr (fun t => (hri t).symm)⟩

end Bolza.PaperSkeleton.Straightening.CrosscutLimits
