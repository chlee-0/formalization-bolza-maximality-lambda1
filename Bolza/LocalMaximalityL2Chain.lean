/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
@[expose] public section
noncomputable section
set_option autoImplicit false
namespace Bolza.LocalMaximalityL2Chain
open Topology MeasureTheory Filter
open scoped ENNReal InnerProductSpace
variable {X : Type*} [MeasurableSpace X] {m : Measure X}

def multiply (a : X → ℝ) (ha : MemLp a ∞ m) (g : Lp ℝ 2 m) : Lp ℝ 2 m :=
  (ha.fun_mul (Lp.memLp g)).toLp _

theorem multiply_ae (a : X → ℝ) (ha : MemLp a ∞ m) (g : Lp ℝ 2 m) :
    multiply a ha g =ᵐ[m] fun x => a x*g x :=
  (show MemLp (fun x => a x*g x) 2 m from ha.fun_mul (Lp.memLp g)).coeFn_toLp

theorem multiply_norm (a : X → ℝ) (ha : MemLp a ∞ m) (g : Lp ℝ 2 m)
    (C : ℝ) (hb : ∀ᵐ x ∂m, ‖a x‖≤C) : ‖multiply a ha g‖≤C*‖g‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [multiply_ae a ha g,hb] with x hx hb
  rw [hx,norm_mul]
  exact mul_le_mul_of_nonneg_right hb (norm_nonneg _)

theorem weighted_integrable (a : X → ℝ) (ha : MemLp a ∞ m) (g h : Lp ℝ 2 m) :
    Integrable (fun x => a x*g x*h x) m := by
  apply ((Lp.memLp g).integrable_mul (Lp.memLp h)).mul_of_top_right ha |>.congr
  filter_upwards with x
  simp only [Pi.mul_apply]
  ring

theorem weighted_inner (a : X → ℝ) (ha : MemLp a ∞ m) (g h : Lp ℝ 2 m) :
    (∫ x,a x*g x*h x ∂m)=inner ℝ g (multiply a ha h) := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [multiply_ae a ha h] with x hx
  simp only [hx,Real.inner_apply]
  ring

theorem weighted_bound (a : X → ℝ) (ha : MemLp a ∞ m) (g h : Lp ℝ 2 m)
    (C : ℝ) (hb : ∀ᵐ x ∂m, ‖a x‖≤C) :
    |∫ x,a x*g x*h x ∂m|≤C*‖g‖*‖h‖ := by
  rw [weighted_inner a ha g h]
  have hh := norm_inner_le_norm (𝕜 := ℝ) g (multiply a ha h)
  rw [Real.norm_eq_abs] at hh
  calc
    _ ≤ ‖g‖*‖multiply a ha h‖ := hh
    _ ≤ ‖g‖*(C*‖h‖) := mul_le_mul_of_nonneg_left (multiply_norm a ha h C hb) (norm_nonneg _)
    _ = _ := by ring

/-- Strong L2 convergence and bounded AE coefficient convergence suffice for every L2 pairing.
No finite-measure or pointwise domination of the varying L2 inputs is assumed. -/
theorem weighted_pair_tendsto (g : ℕ → Lp ℝ 2 m) (g0 h : Lp ℝ 2 m)
    (hg : Tendsto g atTop (𝓝 g0)) (a : ℕ → X → ℝ) (a0 : X → ℝ)
    (C : ℝ) (ha : ∀ n,AEStronglyMeasurable (a n) m)
    (hb : ∀ n,∀ᵐ x ∂m,‖a n x‖≤C)
    (ht : ∀ᵐ x ∂m,Tendsto (fun n => a n x) atTop (𝓝 (a0 x))) :
    Tendsto (fun n => ∫ x,a n x*g n x*h x ∂m) atTop
      (𝓝 (∫ x,a0 x*g0 x*h x ∂m)) := by
  have hm (n : ℕ) : MemLp (a n) ∞ m := memLp_top_of_bound (ha n) C (hb n)
  have he (n : ℕ) : |∫ x,a n x*(g n-g0) x*h x ∂m|≤C*‖g n-g0‖*‖h‖ :=
    weighted_bound (a n) (hm n) (g n-g0) h C (hb n)
  have hz : Tendsto (fun n => C*‖g n-g0‖*‖h‖) atTop (𝓝 0) := by
    simpa using (((tendsto_const_nhds (x := C)).mul
      ((hg.sub (tendsto_const_nhds (x := g0))).norm)).mul (tendsto_const_nhds (x := ‖h‖)))
  have herr : Tendsto (fun n => ∫ x,a n x*(g n-g0) x*h x ∂m) atTop (𝓝 0) :=
    squeeze_zero_norm (fun n => by simpa only [Real.norm_eq_abs] using he n) hz
  have hfix : Tendsto (fun n => ∫ x,a n x*g0 x*h x ∂m) atTop
      (𝓝 (∫ x,a0 x*g0 x*h x ∂m)) := by
    apply tendsto_integral_of_dominated_convergence (fun x => C*‖g0 x‖*‖h x‖)
    · intro n
      exact ((ha n).mul (Lp.aestronglyMeasurable g0)).mul (Lp.aestronglyMeasurable h)
    · simpa only [Pi.mul_apply,mul_assoc] using
        (((Lp.memLp g0).norm.integrable_mul (Lp.memLp h).norm).const_mul C)
    · intro n
      filter_upwards [hb n] with x hx
      simp only [norm_mul]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hx (norm_nonneg _)) (norm_nonneg _)
    · filter_upwards [ht] with x hx
      exact (hx.mul tendsto_const_nhds).mul tendsto_const_nhds
  have hall := herr.add hfix
  simp only [zero_add] at hall
  apply hall.congr
  intro n
  rw [← integral_add (weighted_integrable (a n) (hm n) (g n-g0) h)
    (weighted_integrable (a n) (hm n) g0 h)]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (g n) g0] with x hx
  rw [hx]
  simp only [Pi.sub_apply]
  ring
/-- The actual L2 pairing with a fixed square-integrable test is continuous. -/
theorem pair_tendsto (f : ℕ → Lp ℝ 2 m) (f0 : Lp ℝ 2 m)
    (hf : Tendsto f atTop (𝓝 f0)) (h : X → ℝ) (hh : MemLp h 2 m) :
    Tendsto (fun n => ∫ x,f n x*h x ∂m) atTop (𝓝 (∫ x,f0 x*h x ∂m)) := by
  have hi (q : Lp ℝ 2 m) : inner ℝ q (hh.toLp h)=∫ x,q x*h x ∂m := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hh.coeFn_toLp] with x hx
    simp only [Real.inner_apply,hx]
  have ht : Tendsto (fun n => inner ℝ (f n) (hh.toLp h)) atTop
      (𝓝 (inner ℝ f0 (hh.toLp h))) := hf.inner tendsto_const_nhds
  simpa only [hi] using ht
end Bolza.LocalMaximalityL2Chain

run_cmd do
  for n in [``Bolza.LocalMaximalityL2Chain.multiply,
    ``Bolza.LocalMaximalityL2Chain.multiply_ae,
    ``Bolza.LocalMaximalityL2Chain.multiply_norm,
    ``Bolza.LocalMaximalityL2Chain.weighted_integrable,
    ``Bolza.LocalMaximalityL2Chain.weighted_inner,
    ``Bolza.LocalMaximalityL2Chain.weighted_bound,
    ``Bolza.LocalMaximalityL2Chain.weighted_pair_tendsto,
    ``Bolza.LocalMaximalityL2Chain.pair_tendsto] do
    let i ← Lean.getConstInfo n
    if i.type.hasSorry then Lean.throwError m!"{n}: recovery in type"
    if let some e := i.value? then
      if e.hasSorry then Lean.throwError m!"{n}: recovery in body"
