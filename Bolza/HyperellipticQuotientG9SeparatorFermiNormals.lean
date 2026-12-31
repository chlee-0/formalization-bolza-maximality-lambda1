/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.Straightening.CrosscutChords
import all Bolza.PaperSkeleton.Straightening.CrosscutChords
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.HyperellipticQuotientG9SeparatorFermiNormals

open Bolza.PaperSkeleton.Straightening.CrosscutChords

/-- Twice the signed normal component in a unit diameter frame. -/
def normal (u z : ℂ) : ℝ := -2 * (u⁻¹ * z).im

theorem normal_smul (u : ℂ) (a : ℝ) (z : ℂ) : normal u (a • z) = a * normal u z := by
  have h : u⁻¹ * (a • z) = (a : ℂ) * (u⁻¹ * z) := by
    rw [Algebra.mul_smul_comm, Complex.real_smul]
  simp only [normal, h, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, add_zero]
  ring

private def normalLinear (u v : ℂ) : ℂ →ₗ[ℝ] ℝ × ℝ where
  toFun z := (normal u z, normal v z)
  map_add' z w := by
    apply Prod.ext <;> simp only [normal, Complex.add_im, mul_add, Prod.fst_add, Prod.snd_add]
  map_smul' a z := by
    apply Prod.ext <;> simp only [normal_smul, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
      RingHom.id_apply]

private theorem normalLinear_injective (u v : ℂ) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hne : v ≠ u) (hneg : v ≠ -u) : Function.Injective (normalLinear u v) := by
  have hu₀ : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; exact one_ne_zero)
  have hu' : u ≠ -v := by
    intro h
    exact hneg (by simpa only [neg_neg] using (congrArg Neg.neg h).symm)
  have hnonzero := imag_div_ne_zero v u hv hu (Ne.symm hne) hu'
  have hzero (z : ℂ) (hz : normalLinear u v z = 0) : z = 0 := by
    have hf : normal u z = 0 := congrArg Prod.fst hz
    have hs : normal v z = 0 := congrArg Prod.snd hz
    have him : (u⁻¹ * z).im = 0 := (mul_eq_zero.mp hf).resolve_left (by norm_num)
    have hjm : (v⁻¹ * z).im = 0 := (mul_eq_zero.mp hs).resolve_left (by norm_num)
    let r := (u⁻¹ * z).re
    have he : u⁻¹ * z = (r : ℂ) :=
      Complex.ext (by simp [r]) (by simpa only [Complex.ofReal_im] using him)
    have hz' : z = u * (r : ℂ) := by
      rw [← he, ← mul_assoc, mul_inv_cancel₀ hu₀, one_mul]
    have hr : (v⁻¹ * u).im * r = 0 := by
      rw [hz', ← mul_assoc, Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re,
        mul_zero, zero_add] at hjm
      exact hjm
    have hr₀ := (mul_eq_zero.mp hr).resolve_left hnonzero
    rw [hz', hr₀, Complex.ofReal_zero, mul_zero]
  intro z w h
  apply sub_eq_zero.mp
  apply hzero
  rw [map_sub, h, sub_self]

/-- The two signed normal components are simultaneous linear coordinates. -/
theorem exists_normal_equiv (u v : ℂ) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hne : v ≠ u) (hneg : v ≠ -u) :
    ∃ e : ℂ ≃L[ℝ] (ℝ × ℝ), ∀ z, e z = (normal u z, normal v z) := by
  have hdim : Module.finrank ℝ ℂ = Module.finrank ℝ (ℝ × ℝ) := by
    rw [Module.finrank_prod, Module.finrank_self, Complex.finrank_real_complex]
  exact ⟨((normalLinear u v).linearEquivOfInjective
    (normalLinear_injective u v hu hv hne hneg) hdim).toContinuousLinearEquiv, fun _ => rfl⟩

end Bolza.HyperellipticQuotientG9SeparatorFermiNormals
