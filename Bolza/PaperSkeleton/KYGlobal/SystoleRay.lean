/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.SurfaceTheta.DoubleTrial.Integrals.Quotient
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The trial function of the distance to one closed geodesic of length `ell ≤ 2.73` on an area `4π`.
Every normal ray satisfies a polynomial inequality, so no area rearrangement is necessary.
The premise `polar` of `quotient_le` is the area formula in normal coordinates. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Real

namespace Bolza.PaperSkeleton.KYGlobal.SystoleRay

open Bolza.PaperSkeleton.SurfaceTheta.DoubleTrial.Integrals.Quotient (centeredMass)

/-- The profile of the KY text in the coordinate `z = a sinh r`, `a = ell/(2π)`. -/
def g (z : ℝ) : ℝ := 1 - 9 * z ^ 2 + 18 * z ^ 3 - 14 * z ^ 4 + 4 * z ^ 5
def dg (z : ℝ) : ℝ := -18 * z + 54 * z ^ 2 - 56 * z ^ 3 + 20 * z ^ 4
def M (t : ℝ) : ℝ := t - 6 * t ^ 3 + 9 * t ^ 4 + 53 / 5 * t ^ 5 - 158 / 3 * t ^ 6 + 576 / 7 * t ^ 7 - 72 * t ^ 8 + 340 / 9 * t ^ 9 - 56 / 5 * t ^ 10 + 16 / 11 * t ^ 11
def A (t : ℝ) : ℝ := t - 3 * t ^ 3 + 9 / 2 * t ^ 4 - 14 / 5 * t ^ 5 + 2 / 3 * t ^ 6
def D0 (t : ℝ) : ℝ := 108 * t ^ 3 - 486 * t ^ 4 + 4932 / 5 * t ^ 5 - 1128 * t ^ 6 + 5296 / 7 * t ^ 7 - 280 * t ^ 8 + 400 / 9 * t ^ 9
def D1 (t : ℝ) : ℝ := 324 / 5 * t ^ 5 - 324 * t ^ 6 + 4932 / 7 * t ^ 7 - 846 * t ^ 8 + 5296 / 9 * t ^ 9 - 224 * t ^ 10 + 400 / 11 * t ^ 11

theorem hasDerivAt_mono (c : ℝ) (n : ℕ) (z : ℝ) : HasDerivAt (fun t : ℝ => c * t ^ n) (c * (n * z ^ (n - 1))) z :=
  (hasDerivAt_pow n z).const_mul c

theorem hg (z : ℝ) : HasDerivAt g (dg z) z := by
  have h := ((((hasDerivAt_const z (1 : ℝ)).sub (hasDerivAt_mono 9 2 z)).add (hasDerivAt_mono 18 3 z)).sub
    (hasDerivAt_mono 14 4 z)).add (hasDerivAt_mono 4 5 z)
  refine h.congr_deriv ?_
  simp only [dg]; push_cast; ring

theorem hA (z : ℝ) : HasDerivAt A (g z) z := by
  have h := ((((hasDerivAt_id' z).sub (hasDerivAt_mono 3 3 z)).add (hasDerivAt_mono (9 / 2) 4 z)).sub
    (hasDerivAt_mono (14 / 5) 5 z)).add (hasDerivAt_mono (2 / 3) 6 z)
  refine h.congr_deriv ?_
  simp only [g]; push_cast; ring

theorem hM (z : ℝ) : HasDerivAt M (g z ^ 2) z := by
  have h := (((((((((hasDerivAt_id' z).sub (hasDerivAt_mono 6 3 z)).add (hasDerivAt_mono 9 4 z)).add
    (hasDerivAt_mono (53 / 5) 5 z)).sub (hasDerivAt_mono (158 / 3) 6 z)).add (hasDerivAt_mono (576 / 7) 7 z)).sub
    (hasDerivAt_mono 72 8 z)).add (hasDerivAt_mono (340 / 9) 9 z)).sub (hasDerivAt_mono (56 / 5) 10 z)).add
    (hasDerivAt_mono (16 / 11) 11 z)
  refine h.congr_deriv ?_
  simp only [g]; push_cast; ring

theorem hD0 (z : ℝ) : HasDerivAt D0 (dg z ^ 2) z := by
  have h := ((((((hasDerivAt_mono 108 3 z).sub (hasDerivAt_mono 486 4 z)).add (hasDerivAt_mono (4932 / 5) 5 z)).sub
    (hasDerivAt_mono 1128 6 z)).add (hasDerivAt_mono (5296 / 7) 7 z)).sub (hasDerivAt_mono 280 8 z)).add
    (hasDerivAt_mono (400 / 9) 9 z)
  refine h.congr_deriv ?_
  simp only [dg]; push_cast; ring

theorem hD1 (z : ℝ) : HasDerivAt D1 (dg z ^ 2 * z ^ 2) z := by
  have h := ((((((hasDerivAt_mono (324 / 5) 5 z).sub (hasDerivAt_mono 324 6 z)).add (hasDerivAt_mono (4932 / 7) 7 z)).sub
    (hasDerivAt_mono 846 8 z)).add (hasDerivAt_mono (5296 / 9) 9 z)).sub (hasDerivAt_mono 224 10 z)).add
    (hasDerivAt_mono (400 / 11) 11 z)
  refine h.congr_deriv ?_
  simp only [dg]; push_cast; ring

theorem D0_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ D0 t := by
  have hm : Monotone D0 := monotone_of_deriv_nonneg (fun z => (hD0 z).differentiableAt)
    (fun z => by rw [(hD0 z).deriv]; positivity)
  have h := hm ht
  simpa [D0] using h

/-- The inequality on one ray. The certificate is the row of Bernstein coefficients of degree 11. -/
theorem scalar_le {q t : ℝ} (hq : q ≤ 118 / 625) (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    q * D0 t + D1 t + t / 1000 ≤ 383 / 100 * (M t - A t ^ 2) := by
  have hs : 0 ≤ 1 - t := sub_nonneg.mpr h1
  have hq' := mul_le_mul_of_nonneg_right hq (D0_nonneg h0)
  have hb : 0 ≤ t * (3829 / 1000 * (1 - t) ^ 11 + 38289 / 1000 * t * (1 - t) ^ 10 + 644623 / 5000 * t ^ 2 * (1 - t) ^ 9
      + 1091541 / 5000 * t ^ 3 * (1 - t) ^ 8 + 2392321 / 12500 * t ^ 4 * (1 - t) ^ 7 + 1005709 / 9375 * t ^ 5 * (1 - t) ^ 6
      + 6718633 / 131250 * t ^ 6 * (1 - t) ^ 5 + 2587289 / 210000 * t ^ 7 * (1 - t) ^ 4 + 18037 / 7000 * t ^ 8 * (1 - t) ^ 3
      + 2921 / 262500 * t ^ 9 * (1 - t) ^ 2 + 5909 / 5775000 * t ^ 10 * (1 - t) + 67 / 34650000 * t ^ 11) := by positivity
  have he : 383 / 100 * (M t - A t ^ 2) - (118 / 625 * D0 t + D1 t + t / 1000) =
      t * (3829 / 1000 * (1 - t) ^ 11 + 38289 / 1000 * t * (1 - t) ^ 10 + 644623 / 5000 * t ^ 2 * (1 - t) ^ 9
      + 1091541 / 5000 * t ^ 3 * (1 - t) ^ 8 + 2392321 / 12500 * t ^ 4 * (1 - t) ^ 7 + 1005709 / 9375 * t ^ 5 * (1 - t) ^ 6
      + 6718633 / 131250 * t ^ 6 * (1 - t) ^ 5 + 2587289 / 210000 * t ^ 7 * (1 - t) ^ 4 + 18037 / 7000 * t ^ 8 * (1 - t) ^ 3
      + 2921 / 262500 * t ^ 9 * (1 - t) ^ 2 + 5909 / 5775000 * t ^ 10 * (1 - t) + 67 / 34650000 * t ^ 11) := by
    simp only [M, A, D0, D1]; ring
  linarith

/-- A primitive stays differentiable after the cut at `1` if its derivative is zero there. -/
theorem clamp {P p : ℝ → ℝ} (hP : ∀ z, HasDerivAt P (p z) z) (h1 : p 1 = 0) (z : ℝ) :
    HasDerivAt (fun z => P (min z 1)) (p (min z 1)) z := by
  rcases lt_trichotomy z 1 with h | rfl | h
  · rw [min_eq_left h.le]
    refine (hP z).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds h] with y hy using by rw [min_eq_left (le_of_lt hy)]
  · rw [min_self, h1, ← hasDerivWithinAt_univ, ← Iic_union_Ici (a := (1 : ℝ))]
    refine HasDerivWithinAt.union ?_ ?_
    · exact (h1 ▸ (hP 1).hasDerivWithinAt).congr (fun y hy => by rw [min_eq_left hy]) (by rw [min_self])
    · exact (hasDerivWithinAt_const (1 : ℝ) _ (P 1)).congr (fun y hy => by rw [min_eq_right hy]) (by rw [min_self])
  · rw [min_eq_right h.le, h1]
    refine (hasDerivAt_const z (P 1)).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds h] with y hy using by rw [min_eq_right (le_of_lt hy)]

/-- The area coordinate of a radius, cut at `1`. -/
def tr (a r : ℝ) : ℝ := min (a * sinh r) 1
/-- The trial function of the distance, its derivative and its energy density. -/
def G (a r : ℝ) : ℝ := g (tr a r)
def dG (a r : ℝ) : ℝ := dg (tr a r) * (a * cosh r)
def H (a r : ℝ) : ℝ := dg (tr a r) ^ 2 * (a ^ 2 + tr a r ^ 2)

theorem dg_one : dg 1 = 0 := by norm_num [dg]
theorem g_one : g 1 = 0 := by norm_num [g]
theorem tr_continuous (a : ℝ) : Continuous (tr a) := (continuous_const.mul continuous_sinh).min continuous_const
theorem g_continuous : Continuous g := by unfold g; fun_prop
theorem dg_continuous : Continuous dg := by unfold dg; fun_prop
theorem tr_le (a r : ℝ) : tr a r ≤ 1 := min_le_right _ _
theorem tr_nonneg {a r : ℝ} (ha : 0 ≤ a) (hr : 0 ≤ r) : 0 ≤ tr a r :=
  le_min (mul_nonneg ha (sinh_nonneg_iff.mpr hr)) zero_le_one
theorem tr_pos {a r : ℝ} (ha : 0 < a) (hr : 0 < r) : 0 < tr a r :=
  lt_min (mul_pos ha (sinh_pos_iff.mpr hr)) one_pos

theorem G_hasDerivAt (a r : ℝ) : HasDerivAt (G a) (dG a r) r := by
  have h := (clamp hg dg_one (a * sinh r)).comp r ((hasDerivAt_sinh r).const_mul a)
  exact h

/-- The squared slope is the energy density. -/
theorem dG_sq (a r : ℝ) : dG a r ^ 2 = H a r := by
  unfold dG H
  rcases le_total (a * sinh r) 1 with h | h
  · have ht : tr a r = a * sinh r := min_eq_left h
    rw [ht]
    have hc := cosh_sq r
    calc (dg (a * sinh r) * (a * cosh r)) ^ 2 = dg (a * sinh r) ^ 2 * (a ^ 2 * cosh r ^ 2) := by ring
      _ = _ := by rw [hc]; ring
  · have ht : tr a r = 1 := min_eq_right h
    rw [ht, dg_one]; ring

theorem exists_bound {p : ℝ → ℝ} (hp : Continuous p) {a : ℝ} (ha : 0 ≤ a) :
    ∃ B, ∀ r, 0 ≤ r → |p (tr a r)| ≤ B := by
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn hp.continuousOn
  exact ⟨B, fun r hr => hB _ ⟨tr_nonneg ha hr, tr_le a r⟩⟩

theorem H_continuous (a : ℝ) : Continuous fun z => dg z ^ 2 * (a ^ 2 + z ^ 2) :=
  (dg_continuous.pow 2).mul (continuous_const.add (continuous_id.pow 2))

/-- The trial function is Lipschitz on the possible distances. -/
theorem exists_lipschitz {a : ℝ} (ha : 0 ≤ a) : ∃ K : NNReal, LipschitzOnWith K (G a) (Ici 0) := by
  obtain ⟨B, hB⟩ := exists_bound (H_continuous a) ha
  have hB1 : 0 ≤ B + 1 := by linarith [(abs_nonneg _).trans (hB 0 le_rfl)]
  refine ⟨Real.toNNReal (B + 1), ?_⟩
  refine (convex_Ici 0).lipschitzOnWith_of_nnnorm_hasDerivWithin_le (fun r _ => (G_hasDerivAt a r).hasDerivWithinAt) ?_
  intro r hr
  rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hB1, coe_nnnorm, Real.norm_eq_abs]
  change |dG a r| ≤ B + 1
  have h2 : |dG a r| ^ 2 ≤ B := by rw [sq_abs, dG_sq]; exact (le_abs_self _).trans (hB r hr)
  nlinarith [sq_nonneg (|dG a r| - 1), abs_nonneg (dG a r)]

/-- Integral along one ray of length `c`. -/
theorem ray {P p : ℝ → ℝ} (hP : ∀ z, HasDerivAt P (p z) z) (hp : Continuous p) (h1 : p 1 = 0) (h0 : P 0 = 0)
    {a : ℝ} (ha : a ≠ 0) (c : ℝ) : ∫ r in (0 : ℝ)..c, p (tr a r) * cosh r = P (tr a c) / a := by
  have hd (r : ℝ) : HasDerivAt (fun r => P (tr a r) / a) (p (tr a r) * cosh r) r := by
    refine (((clamp hP h1 (a * sinh r)).comp r ((hasDerivAt_sinh r).const_mul a)).div_const a).congr_deriv ?_
    change p (tr a r) * (a * cosh r) / a = _
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hd r)
    (((hp.comp (tr_continuous a)).mul continuous_cosh).intervalIntegrable _ _)]
  have : tr a 0 = 0 := by simp [tr]
  simp [this, h0]

/-- Cauchy–Schwarz against a constant. -/
theorem sq_integral_le {Φ : Type*} [MeasurableSpace Φ] (μ : Measure Φ) [IsFiniteMeasure μ] {f : Φ → ℝ}
    (hf : Integrable f μ) (hf2 : Integrable (fun s => f s ^ 2) μ) (hb : 0 < μ.real univ) :
    (∫ s, f s ∂μ) ^ 2 ≤ μ.real univ * ∫ s, f s ^ 2 ∂μ := by
  set b := μ.real univ
  set I := ∫ s, f s ∂μ
  have h : 0 ≤ ∫ s, (b ^ 2 * f s ^ 2 - 2 * b * I * f s + I ^ 2) ∂μ :=
    integral_nonneg fun s => by change 0 ≤ b ^ 2 * f s ^ 2 - 2 * b * I * f s + I ^ 2; nlinarith [sq_nonneg (b * f s - I)]
  have h2 := hf2.const_mul (b ^ 2)
  have h3 := hf.const_mul (2 * b * I)
  rw [integral_add (f := fun s => b ^ 2 * f s ^ 2 - 2 * b * I * f s) (g := fun _ => I ^ 2) (h2.sub h3) (integrable_const _), integral_sub h2 h3, integral_const_mul, integral_const_mul,
    integral_const, smul_eq_mul] at h
  change 0 ≤ b ^ 2 * (∫ s, f s ^ 2 ∂μ) - 2 * b * I * I + b * I ^ 2 at h
  have h4 : 0 ≤ b * (b * (∫ s, f s ^ 2 ∂μ) - I ^ 2) := by linarith
  linarith [nonneg_of_mul_nonneg_right h4 hb]

theorem centeredMass_eq {Y : Type*} [MeasurableSpace Y] (ν : Measure Y) [IsFiniteMeasure ν] {F : Y → ℝ}
    (hF : Integrable F ν) (hF2 : Integrable (fun x => F x ^ 2) ν) (hν : ν.real univ ≠ 0) :
    centeredMass ν F = (∫ x, F x ^ 2 ∂ν) - (∫ x, F x ∂ν) ^ 2 / ν.real univ := by
  unfold centeredMass
  set m := (∫ y, F y ∂ν) / ν.real univ with hm
  have he : (fun x => (F x - m) ^ 2) = fun x => F x ^ 2 - 2 * m * F x + m ^ 2 := by funext x; ring
  have h3 := hF.const_mul (2 * m)
  rw [he, integral_add (f := fun x => F x ^ 2 - 2 * m * F x) (g := fun _ => m ^ 2) (hF2.sub h3) (integrable_const _), integral_sub hF2 h3, integral_const_mul, integral_const,
    smul_eq_mul, hm]
  field_simp
  ring

/-- **The systole step.** `Y` is the surface, `d` the distance to one closed geodesic of length `ell`, `Φ` the
set of its feet on both sides and `c` the cut radius. `polar` is the area formula. The trial `G a ∘ d` has
positive centered mass and quotient at most `3.83`, which is less than the level `3.83818`. -/
theorem quotient_le {Y Φ : Type*} [MeasurableSpace Y] [MeasurableSpace Φ] (ν : Measure Y) (μ : Measure Φ)
    [IsFiniteMeasure ν] [IsFiniteMeasure μ] {d : Y → ℝ} {c : Φ → ℝ} {ell : ℝ} (hell : 0 < ell) (hle : ell ≤ 273 / 100)
    (hν : ν.real univ = 4 * π) (hμ : μ.real univ = 2 * ell) (hd : Measurable d) (hd0 : ∀ y, 0 ≤ d y)
    (hc : Measurable c) (hc0 : ∀ s, 0 < c s)
    (polar : ∀ h : ℝ → ℝ, Continuous h → (∃ B, ∀ r, 0 ≤ r → |h r| ≤ B) →
      ∫ y, h (d y) ∂ν = ∫ s, (∫ r in (0 : ℝ)..c s, h r * cosh r) ∂μ) :
    0 < centeredMass ν (fun y => G (ell / (2 * π)) (d y)) ∧
      (∫ y, H (ell / (2 * π)) (d y) ∂ν) / centeredMass ν (fun y => G (ell / (2 * π)) (d y)) ≤ 383 / 100 := by
  have hpi := pi_pos
  set a := ell / (2 * π) with ha'
  have ha : 0 < a := by positivity
  have hq : a ^ 2 ≤ 118 / 625 := by
    have h1 : a ≤ 273 / 100 / (2 * 3.1415) := by
      rw [ha']; exact div_le_div₀ (by norm_num) hle (by norm_num) (by linarith [Real.pi_gt_d6])
    calc a ^ 2 ≤ (273 / 100 / (2 * 3.1415)) ^ 2 := pow_le_pow_left₀ ha.le h1 2
      _ ≤ _ := by norm_num
  let t := fun s => tr a (c s)
  have ht : Measurable t := (tr_continuous a).measurable.comp hc
  have int {p : ℝ → ℝ} (hp : Continuous p) : Integrable (fun s => p (t s)) μ := by
    obtain ⟨B, hB⟩ := exists_bound hp ha.le
    exact Integrable.of_bound (hp.measurable.comp ht).aestronglyMeasurable B (ae_of_all _ fun s => hB _ (hc0 s).le)
  have intY {p : ℝ → ℝ} (hp : Continuous p) : Integrable (fun y => p (tr a (d y))) ν := by
    obtain ⟨B, hB⟩ := exists_bound hp ha.le
    exact Integrable.of_bound (hp.measurable.comp ((tr_continuous a).measurable.comp hd)).aestronglyMeasurable B
      (ae_of_all _ fun y => hB _ (hd0 y))
  have tot {P p : ℝ → ℝ} (hP : ∀ z, HasDerivAt P (p z) z) (hp : Continuous p) (h1 : p 1 = 0) (h0 : P 0 = 0) :
      ∫ y, p (tr a (d y)) ∂ν = (∫ s, P (t s) ∂μ) / a := by
    rw [polar (fun r => p (tr a r)) (hp.comp (tr_continuous a)) (exists_bound hp ha.le), ← integral_div]
    exact integral_congr_ae (ae_of_all _ fun s => ray hP hp h1 h0 ha.ne' (c s))
  have hMc : Continuous M := by unfold M; fun_prop
  have hAc : Continuous A := by unfold A; fun_prop
  have hEc : Continuous fun z => a ^ 2 * D0 z + D1 z := by unfold D0 D1; fun_prop
  have eM : ∫ y, G a (d y) ^ 2 ∂ν = (∫ s, M (t s) ∂μ) / a :=
    tot hM (g_continuous.pow 2) (by simp [g_one]) (by simp [M])
  have eA : ∫ y, G a (d y) ∂ν = (∫ s, A (t s) ∂μ) / a := tot hA g_continuous g_one (by simp [A])
  have eE : ∫ y, H a (d y) ∂ν = (∫ s, (a ^ 2 * D0 (t s) + D1 (t s)) ∂μ) / a :=
    tot (P := fun z => a ^ 2 * D0 z + D1 z) (p := fun z => dg z ^ 2 * (a ^ 2 + z ^ 2))
      (fun z => (((hD0 z).const_mul (a ^ 2)).add (hD1 z)).congr_deriv (by ring)) (H_continuous a)
      (by simp [dg_one]) (by simp [D0, D1])
  have hvar : centeredMass ν (fun y => G a (d y)) =
      (∫ y, G a (d y) ^ 2 ∂ν) - (∫ y, G a (d y) ∂ν) ^ 2 / ν.real univ :=
    centeredMass_eq ν (intY g_continuous) (intY (g_continuous.pow 2)) (by rw [hν]; positivity)
  have hCS := sq_integral_le μ (int hAc) (int (hAc.pow 2)) (by rw [hμ]; positivity)
  have hsum : ∫ s, (a ^ 2 * D0 (t s) + D1 (t s)) ∂μ + (∫ s, t s ∂μ) / 1000 ≤
      383 / 100 * ((∫ s, M (t s) ∂μ) - ∫ s, A (t s) ^ 2 ∂μ) := by
    have iM : Integrable (fun s => M (t s)) μ := int hMc
    have iA : Integrable (fun s => A (t s) ^ 2) μ := int (hAc.pow 2)
    have iE : Integrable (fun s => a ^ 2 * D0 (t s) + D1 (t s)) μ := int hEc
    have iT : Integrable (fun s => t s / 1000) μ := (int continuous_id).div_const 1000
    rw [← integral_sub iM iA, ← integral_const_mul, ← integral_div, ← integral_add iE iT]
    exact integral_mono (iE.add iT) ((iM.sub iA).const_mul _)
      (fun s => scalar_le hq (tr_nonneg ha.le (hc0 s).le) (tr_le a (c s)))
  have hT : 0 < ∫ s, t s ∂μ := by
    rw [integral_pos_iff_support_of_nonneg (fun s => (tr_pos ha (hc0 s)).le) (int continuous_id)]
    have hs : Function.support (fun s => t s) = univ := eq_univ_of_forall fun s => (tr_pos ha (hc0 s)).ne'
    rw [hs]
    have : 0 < μ.real univ := by rw [hμ]; positivity
    exact (ENNReal.toReal_pos_iff.mp this).1
  have hEn : 0 ≤ ∫ s, (a ^ 2 * D0 (t s) + D1 (t s)) ∂μ := by
    have h : 0 ≤ ∫ y, H a (d y) ∂ν := integral_nonneg fun y => by unfold H; positivity
    rw [eE] at h
    have h2 := mul_nonneg h ha.le
    rwa [div_mul_cancel₀ _ ha.ne'] at h2
  -- the product of the two constants is `2 ell/(4π) = a`
  have hconst : 2 * ell = a * (4 * π) := by rw [ha']; field_simp; ring
  have hmean : (∫ y, G a (d y) ∂ν) ^ 2 / ν.real univ ≤ (∫ s, A (t s) ^ 2 ∂μ) / a := by
    rw [eA, hν, div_pow, div_div, div_le_div_iff₀ (by positivity) ha]
    rw [hμ, hconst] at hCS
    nlinarith [mul_le_mul_of_nonneg_right hCS ha.le]
  have hmain : (∫ y, H a (d y) ∂ν) + (∫ s, t s ∂μ) / 1000 / a ≤
      383 / 100 * centeredMass ν (fun y => G a (d y)) := by
    have h := div_le_div_of_nonneg_right hsum ha.le
    rw [hvar, eE, eM]
    rw [add_div, mul_div_assoc, sub_div] at h
    linarith
  have hT' : 0 < (∫ s, t s ∂μ) / 1000 / a := by positivity
  have hE' : 0 ≤ ∫ y, H a (d y) ∂ν := by rw [eE]; positivity
  have hpos : 0 < centeredMass ν (fun y => G a (d y)) := by linarith
  exact ⟨hpos, (div_le_iff₀ hpos).mpr (by linarith)⟩

theorem below_level : (383 / 100 : ℝ) < 383818 / 100000 := by norm_num

end Bolza.PaperSkeleton.KYGlobal.SystoleRay

#print axioms Bolza.PaperSkeleton.KYGlobal.SystoleRay.scalar_le
#print axioms Bolza.PaperSkeleton.KYGlobal.SystoleRay.G_hasDerivAt
#print axioms Bolza.PaperSkeleton.KYGlobal.SystoleRay.dG_sq
#print axioms Bolza.PaperSkeleton.KYGlobal.SystoleRay.exists_lipschitz
#print axioms Bolza.PaperSkeleton.KYGlobal.SystoleRay.ray
#print axioms Bolza.PaperSkeleton.KYGlobal.SystoleRay.quotient_le
