/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.Real.Sqrt

/-! The trial energy and eigenvalue bounds are stated for a real bilinear form.
The weak residual identity for a unit trial `h` gives `D h h = z + ⟪r, val h⟫` at `z = 3.83888726`.

The lemma `load_trial_nonpos` uses two table moments to show that the wedge integral is nonpositive.
If `⟪r, val h⟫ ≤ 0`, the Rayleigh inequality bounds the eigenvalue above by `z`.
The lower bound uses the energy of the difference between `h` and a unit eigenvector. -/

set_option autoImplicit false

namespace Bolza.KYBall.TrialEnergyBound

open MeasureTheory
open scoped InnerProductSpace

section Pairs

/-- Values of the integer moment pairs (`KleinResidualIntegerMoments.eval`). -/
noncomputable def value (p : ℤ × ℤ) : ℝ := (p.1 : ℝ) + (p.2 : ℝ) * √2

/-- `value p < 0` for a first entry `≤ 0` and a second entry `≥ 0`. -/
theorem value_neg {p : ℤ × ℤ} (h1 : p.1 ≤ 0) (h2 : 0 ≤ p.2) (h : 2 * p.2 ^ 2 < p.1 ^ 2) : value p < 0 := by
  have hx : (0 : ℝ) ≤ -p.1 := neg_nonneg.mpr (by exact_mod_cast h1)
  have hy : (0 : ℝ) ≤ p.2 * √2 := mul_nonneg (by exact_mod_cast h2) (Real.sqrt_nonneg _)
  have hs : ((p.2 : ℝ) * √2) ^ 2 < (-(p.1 : ℝ)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num), neg_sq, mul_comm]
    exact_mod_cast h
  unfold value
  linarith [(sq_lt_sq₀ hy hx).mp hs]

/-- The scaled moment of `(a + √2 b) q` from the products `a q` and `b q`. -/
theorem value_load (x y : ℤ × ℤ) : value (x.1 + 2 * y.2, x.2 + y.1) = value x + √2 * value y := by
  have h : √(2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  unfold value
  push_cast
  linear_combination -(y.2 : ℝ) * h

end Pairs

section Wedge
variable {X : Type*} [MeasurableSpace X] {ν : Measure X}

/-- Sign of `∫ L Q` from the two table moments. `A`, `B`, `q` are the integer tables: `k L = A + √2 B`, `s Q = q`; `c` is the common
positive factor of the moments (`χ` over the common denominator). -/
theorem load_trial_nonpos {L Q A B q : X → ℝ} {k s c : ℝ} {x y : ℤ × ℤ} (hk : 0 < k) (hs : 0 < s) (hc : 0 < c)
    (hL : ∀ p, k * L p = A p + √2 * B p) (hQ : ∀ p, s * Q p = q p)
    (iA : Integrable (fun p => A p * q p) ν) (iB : Integrable (fun p => B p * q p) ν)
    (hx : ∫ p, A p * q p ∂ν = c * value x) (hy : ∫ p, B p * q p ∂ν = c * value y)
    (hneg : value (x.1 + 2 * y.2, x.2 + y.1) < 0) : ∫ p, L p * Q p ∂ν ≤ 0 := by
  have e : (k * s) * ∫ p, L p * Q p ∂ν = c * value (x.1 + 2 * y.2, x.2 + y.1) := by
    rw [value_load, mul_add, ← hx, mul_left_comm, ← hy, ← integral_const_mul, ← integral_const_mul,
      ← integral_add iA (iB.const_mul _)]
    refine integral_congr_ae (.of_forall fun p => ?_)
    change k * s * (L p * Q p) = A p * q p + √2 * (B p * q p)
    rw [← hQ p]
    linear_combination (s * Q p) * hL p
  have h := mul_neg_of_pos_of_neg hc hneg
  rw [← e] at h
  exact (neg_of_mul_neg_right h (mul_pos hk hs).le).le

/-- The native transfer is for squares and holds for each shift. The shifts `z` and `z - 1` give the product. -/
theorem inner_of_squares {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {w u : H} {L Q : X → ℝ} {C : ℝ}
    (iL : Integrable (fun p => L p ^ 2) ν) (iQ : Integrable (fun p => Q p ^ 2) ν) (iLQ : Integrable (fun p => L p * Q p) ν)
    (hw : ‖w‖ ^ 2 = C * ∫ p, L p ^ 2 ∂ν) (hu : ‖u‖ ^ 2 = C * ∫ p, Q p ^ 2 ∂ν)
    (hwu : ‖w + u‖ ^ 2 = C * ∫ p, (L p + Q p) ^ 2 ∂ν) : ⟪w, u⟫_ℝ = C * ∫ p, L p * Q p ∂ν := by
  have e : ∫ p, (L p + Q p) ^ 2 ∂ν = ∫ p, L p ^ 2 ∂ν + 2 * ∫ p, L p * Q p ∂ν + ∫ p, Q p ^ 2 ∂ν := by
    have i2 : Integrable (fun p => 2 * (L p * Q p)) ν := iLQ.const_mul 2
    have i3 : Integrable (fun p => L p ^ 2 + 2 * (L p * Q p)) ν := iL.add i2
    rw [← integral_const_mul, ← integral_add iL i2, ← integral_add i3 iQ]
    exact integral_congr_ae (.of_forall fun p => by ring)
  rw [norm_add_sq_real, hw, hu, e] at hwu
  linarith

end Wedge

section Forms
variable {V H : Type*} [AddCommGroup V] [Module ℝ V] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {val : V →ₗ[ℝ] H} {D : LinearMap.BilinForm ℝ V} {h p : V} {r : H} {lam : ℝ}

/-- The energy of the unit trial lies in `[z - 4.8e-8, z]`. The first part uses the native residual norm. -/
theorem trial_energy (hh : ‖val h‖ = 1) (hr : ‖r‖ ^ 2 ≤ 23 / 10 ^ 16) (hneg : ⟪r, val h⟫_ℝ ≤ 0)
    (hweak : ∀ t, D h t - 3.83888726 * ⟪val h, val t⟫_ℝ = ⟪r, val t⟫_ℝ) :
    3.83888726 - 48 / 1000000000 ≤ D h h ∧ D h h ≤ 3.83888726 := by
  have e := hweak h
  rw [real_inner_self_eq_norm_sq, hh] at e
  have hn : ‖r‖ ≤ 48 / 1000000000 := (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp (hr.trans (by norm_num))
  have hi := (abs_le.mp (abs_real_inner_le_norm r (val h))).1
  rw [hh, mul_one] at hi
  constructor <;> linarith

/-- The frame estimate independent of the common sign is `D h h ≤ 4`. -/
theorem trial_energy_le_four (hh : ‖val h‖ = 1) (hr : ‖r‖ ^ 2 ≤ 23 / 10 ^ 16)
    (hweak : ∀ t, D h t - 3.83888726 * ⟪val h, val t⟫_ℝ = ⟪r, val t⟫_ℝ) : D h h ≤ 4 := by
  have e := hweak h
  rw [real_inner_self_eq_norm_sq, hh] at e
  have hn : ‖r‖ ≤ 48 / 1000000000 := (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp (hr.trans (by norm_num))
  have hi := real_inner_le_norm r (val h)
  rw [hh, mul_one] at hi
  linarith

/-- The Rayleigh inequality for a unit trial gives the upper bound. -/
theorem first_upper (hh : ‖val h‖ = 1) (hray : lam * ‖val h‖ ^ 2 ≤ D h h) (hD : D h h ≤ 3.83888726) :
    lam ≤ 3838887282 / 1000000000 := by
  rw [hh] at hray
  linarith

/-- `D h h = lam (1 - ‖val (h - p)‖ ^ 2) + D (h - p) (h - p)` for a unit eigen column `p`. -/
theorem energy_identity (hs : ∀ u v, D u v = D v u) (hh : ‖val h‖ = 1) (hp : ‖val p‖ = 1)
    (heig : ∀ t, D p t = lam * ⟪val p, val t⟫_ℝ) :
    D h h = lam * (1 - ‖val (h - p)‖ ^ 2) + D (h - p) (h - p) := by
  have hn := norm_sub_sq_real (val h) (val p)
  rw [hh, hp, real_inner_comm] at hn
  have h1 := heig h
  have h2 := heig p
  rw [real_inner_self_eq_norm_sq, hp] at h2
  rw [map_sub val, hn]
  simp only [map_sub, LinearMap.sub_apply, hs h p, h1, h2]
  ring

/-- The trial energy and the energy of the error give a lower bound on `lam`.
Nonnegativity of the form and the unit eigenvector identity imply `0 ≤ lam`. -/
theorem first_lower (hs : ∀ u v, D u v = D v u) (h0 : ∀ u, 0 ≤ D u u) (hh : ‖val h‖ = 1) (hp : ‖val p‖ = 1)
    (heig : ∀ t, D p t = lam * ⟪val p, val t⟫_ℝ)
    (hE : D (h - p) (h - p) ≤ (7 / 100000000 : ℝ) ^ 2) (hD : 3.83888726 - 48 / 1000000000 ≤ D h h) :
    3838882375554 / 1000000000000 ≤ lam := by
  have e := energy_identity hs hh hp heig
  have hlam : 0 ≤ lam := by
    have := heig p
    rw [real_inner_self_eq_norm_sq, hp] at this
    linarith [h0 p]
  have := mul_nonneg hlam (sq_nonneg ‖val (h - p)‖)
  nlinarith

/-- Combine the residual, sign, Rayleigh and error bounds to enclose the eigenvalue. -/
theorem first_enclosure_of_trial (hs : ∀ u v, D u v = D v u) (h0 : ∀ u, 0 ≤ D u u) (hh : ‖val h‖ = 1) (hp : ‖val p‖ = 1)
    (hr : ‖r‖ ^ 2 ≤ 23 / 10 ^ 16) (hneg : ⟪r, val h⟫_ℝ ≤ 0)
    (hweak : ∀ t, D h t - 3.83888726 * ⟪val h, val t⟫_ℝ = ⟪r, val t⟫_ℝ)
    (heig : ∀ t, D p t = lam * ⟪val p, val t⟫_ℝ) (hray : lam * ‖val h‖ ^ 2 ≤ D h h)
    (hE : D (h - p) (h - p) ≤ (7 / 100000000 : ℝ) ^ 2) :
    3838882375554 / 1000000000000 ≤ lam ∧ lam ≤ 3838887282 / 1000000000 :=
  have t := trial_energy hh hr hneg hweak
  ⟨first_lower hs h0 hh hp heig hE t.1, first_upper hh hray t.2⟩

end Forms

end Bolza.KYBall.TrialEnergyBound

#print axioms Bolza.KYBall.TrialEnergyBound.value_neg
#print axioms Bolza.KYBall.TrialEnergyBound.value_load
#print axioms Bolza.KYBall.TrialEnergyBound.load_trial_nonpos
#print axioms Bolza.KYBall.TrialEnergyBound.inner_of_squares
#print axioms Bolza.KYBall.TrialEnergyBound.trial_energy
#print axioms Bolza.KYBall.TrialEnergyBound.trial_energy_le_four
#print axioms Bolza.KYBall.TrialEnergyBound.first_upper
#print axioms Bolza.KYBall.TrialEnergyBound.energy_identity
#print axioms Bolza.KYBall.TrialEnergyBound.first_lower
#print axioms Bolza.KYBall.TrialEnergyBound.first_enclosure_of_trial
