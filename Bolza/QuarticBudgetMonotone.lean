/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.Convex.Slope
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Monotonicity of the uniform quartic budget

The uniform quartic budget
proposition defines eighteen row majorants `q_j(t)` and claims that every row is
nonnegative and nondecreasing on `(0, r]`, so `0 ≤ Q(t) ≤ Q(r)` for `Q = ∑ q_j`.

This module states the rows LITERALLY from the table (`Inputs.q`, `Inputs.Q`) and proves:

* scalar facts: `c_s = 2s/((1-s)(-log(1-s)))` is nondecreasing with `c_s ≥ 2`;
  `β = c_s(1-s) = 2s/(-log(1-s))` is positive, at most 2 and nonincreasing;
  `(c_s - 2)/s` is nondecreasing (`cs_sub_div_mono`), from the source representation
  `c_s = 2∫₀¹ (1-s)^{-u} du` and convexity of each integrand;
* `Inputs.Q_le_endpoint`: under `Inputs.Valid r` (signs, `S r < 1`, `e^2 < 1`,
  `r^2 < 4π`), `0 ≤ Q(t) ≤ Q(r)` for `0 < t ≤ r`;
* `Inputs.Q_printed`: with the eighteen endpoint inputs `q_j(r) ≤ U_j` as NAMED
  hypotheses, `Q` is `MonotoneOn (0, r]`, `0 ≤ Q r`, and `Q r ≤ 6.20670636715803243 < 6.207`.
  These are exactly the `hQ`/`hQ0` premises of `T3NativeUniformMargin`.

Not proved here: the derivation of the kernel bound from the rows (the proposition's
proof body), any physical `X_B` input bound, or any certified value `q_j(r) ≤ U_j`.
`P4` and all input bounds are parameters. No numerical certificate is replayed.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
namespace Bolza.QuarticBudgetMonotone
open Real Set

def logL (s : ℝ) : ℝ := -Real.log (1 - s)

theorem logL_zero : logL 0 = 0 := by simp [logL]

theorem logL_convex : ConvexOn ℝ (Iio 1) logL := by
  have h : ConvexOn ℝ (Ioi 0) (-Real.log) := strictConcaveOn_log_Ioi.concaveOn.neg
  let g : ℝ →ᵃ[ℝ] ℝ := AffineMap.const ℝ ℝ (1:ℝ) - AffineMap.id ℝ ℝ
  have hg : ∀ s, g s = 1 - s := fun s => rfl
  have hpre : (⇑g ⁻¹' Ioi 0) = Iio 1 := by
    ext s; simp [hg]
  have := h.comp_affineMap g
  rw [hpre] at this
  convert this using 1
  funext s; simp [logL, hg]

theorem logL_pos {s : ℝ} (h0 : 0 < s) (h1 : s < 1) : 0 < logL s := by
  have : Real.log (1 - s) < 0 := Real.log_neg (by linarith) (by linarith)
  simp only [logL]; linarith

theorem le_logL {s : ℝ} (h1 : s < 1) : s ≤ logL s := by
  have := Real.log_le_sub_one_of_pos (show 0 < 1 - s by linarith)
  simp only [logL]; linarith

theorem exp_logL {s : ℝ} (h1 : s < 1) : Real.exp (logL s) = 1 / (1 - s) := by
  simp only [logL, Real.exp_neg, Real.exp_log (show 0 < 1 - s by linarith), one_div]

theorem logL_slope {s₁ s₂ : ℝ} (h0 : 0 < s₁) (h12 : s₁ ≤ s₂) (h1 : s₂ < 1) :
    logL s₁ / s₁ ≤ logL s₂ / s₂ := by
  have := logL_convex.secant_mono (a := 0) (x := s₁) (y := s₂) (by norm_num)
    (by simp; linarith) (by simpa using h1) h0.ne' (by linarith) h12
  simpa [logL_zero] using this

/-- `φ(x) = (exp x - 1)/x`. -/
def phi (x : ℝ) : ℝ := (Real.exp x - 1) / x

theorem phi_mono {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) : phi x ≤ phi y := by
  have := convexOn_exp.secant_mono (a := 0) (x := x) (y := y) (mem_univ _) (mem_univ _)
    (mem_univ _) hx.ne' (by linarith) hxy
  simpa [phi] using this

theorem one_le_phi {x : ℝ} (hx : 0 < x) : 1 ≤ phi x := by
  rw [phi, le_div_iff₀ hx]; linarith [Real.add_one_le_exp x]

/-- `c_s = 2s/((1-s)(-log(1-s)))`. -/
def cs (s : ℝ) : ℝ := 2 * s / ((1 - s) * logL s)

theorem cs_eq {s : ℝ} (h0 : 0 < s) (h1 : s < 1) : cs s = 2 * phi (logL s) := by
  have hL := logL_pos h0 h1
  have h1s : (0:ℝ) < 1 - s := by linarith
  rw [cs, phi, exp_logL h1]
  field_simp
  ring

theorem cs_mono {s₁ s₂ : ℝ} (h0 : 0 < s₁) (h12 : s₁ ≤ s₂) (h1 : s₂ < 1) : cs s₁ ≤ cs s₂ := by
  rw [cs_eq h0 (by linarith), cs_eq (by linarith) h1]
  have hm : logL s₁ ≤ logL s₂ := by
    simp only [logL]; have := Real.log_le_log (show 0 < 1 - s₂ by linarith) (show 1 - s₂ ≤ 1 - s₁ by linarith)
    linarith
  linarith [phi_mono (logL_pos h0 (by linarith)) hm]

theorem two_le_cs {s : ℝ} (h0 : 0 < s) (h1 : s < 1) : 2 ≤ cs s := by
  rw [cs_eq h0 h1]; linarith [one_le_phi (logL_pos h0 h1)]

/-- `β = c_s (1 - s)`. -/
def betaS (s : ℝ) : ℝ := cs s * (1 - s)

theorem betaS_eq {s : ℝ} (h0 : 0 < s) (h1 : s < 1) : betaS s = 2 * s / logL s := by
  have hL := logL_pos h0 h1
  have h1s : (1:ℝ) - s ≠ 0 := by linarith
  rw [betaS, cs]; field_simp

theorem betaS_pos {s : ℝ} (h0 : 0 < s) (h1 : s < 1) : 0 < betaS s := by
  rw [betaS_eq h0 h1]; exact div_pos (by linarith) (logL_pos h0 h1)

theorem betaS_le_two {s : ℝ} (h0 : 0 < s) (h1 : s < 1) : betaS s ≤ 2 := by
  rw [betaS_eq h0 h1, div_le_iff₀ (logL_pos h0 h1)]; linarith [le_logL h1]

theorem betaS_anti {s₁ s₂ : ℝ} (h0 : 0 < s₁) (h12 : s₁ ≤ s₂) (h1 : s₂ < 1) :
    betaS s₂ ≤ betaS s₁ := by
  have hs₂ : 0 < s₂ := by linarith
  rw [betaS_eq h0 (by linarith), betaS_eq hs₂ h1]
  have h := logL_slope h0 h12 h1
  have hL₁ := logL_pos h0 (by linarith)
  have hL₂ := logL_pos hs₂ h1
  rw [div_le_div_iff₀ h0 hs₂] at h
  rw [div_le_div_iff₀ hL₂ hL₁]
  nlinarith

/-- `∫₀¹ exp(uL) du = φ(L)`. -/
theorem integral_exp_mul {L : ℝ} (hL : L ≠ 0) :
    ∫ u in (0:ℝ)..1, Real.exp (u * L) = phi L := by
  rw [intervalIntegral.integral_comp_mul_right (fun x => Real.exp x) hL, integral_exp]
  simp [phi, smul_eq_mul, div_eq_inv_mul]

theorem cs_integral {s : ℝ} (h0 : 0 < s) (h1 : s < 1) :
    cs s = 2 * ∫ u in (0:ℝ)..1, Real.exp (u * logL s) := by
  rw [integral_exp_mul (logL_pos h0 h1).ne', cs_eq h0 h1]

theorem exp_comp_convex {s : Set ℝ} {f : ℝ → ℝ} (hf : ConvexOn ℝ s f) :
    ConvexOn ℝ s (fun x => Real.exp (f x)) := by
  refine ⟨hf.1, fun x hx y hy a b ha hb hab => ?_⟩
  calc Real.exp (f (a • x + b • y)) ≤ Real.exp (a • f x + b • f y) :=
        Real.exp_le_exp.mpr (hf.2 hx hy ha hb hab)
    _ ≤ a • Real.exp (f x) + b • Real.exp (f y) :=
        convexOn_exp.2 (mem_univ _) (mem_univ _) ha hb hab

theorem kernel_slope {u s₁ s₂ : ℝ} (hu : 0 ≤ u) (h0 : 0 < s₁) (h12 : s₁ ≤ s₂) (h1 : s₂ < 1) :
    (Real.exp (u * logL s₁) - 1) / s₁ ≤ (Real.exp (u * logL s₂) - 1) / s₂ := by
  have hc : ConvexOn ℝ (Iio 1) (fun s => u * logL s) := by
    have := logL_convex.smul hu
    convert this using 1
  have := (exp_comp_convex hc).secant_mono (a := 0) (x := s₁) (y := s₂) (by norm_num)
    (by simp; linarith) (by simpa using h1) h0.ne' (by linarith) h12
  simpa [logL_zero] using this

theorem cs_sub_div {s : ℝ} (h0 : 0 < s) (h1 : s < 1) :
    (cs s - 2) / s = 2 * ∫ u in (0:ℝ)..1, (Real.exp (u * logL s) - 1) / s := by
  have hsub : ∫ u in (0:ℝ)..1, (Real.exp (u * logL s) - 1) =
      (∫ u in (0:ℝ)..1, Real.exp (u * logL s)) - 1 := by
    rw [intervalIntegral.integral_sub
      ((by fun_prop : Continuous fun u : ℝ => Real.exp (u * logL s)).intervalIntegrable 0 1)
      (continuous_const.intervalIntegrable 0 1), intervalIntegral.integral_const]
    simp
  rw [intervalIntegral.integral_div, hsub, cs_integral h0 h1]
  ring

theorem cs_sub_div_mono {s₁ s₂ : ℝ} (h0 : 0 < s₁) (h12 : s₁ ≤ s₂) (h1 : s₂ < 1) :
    (cs s₁ - 2) / s₁ ≤ (cs s₂ - 2) / s₂ := by
  rw [cs_sub_div h0 (by linarith), cs_sub_div (by linarith) h1]
  have hi : ∀ s : ℝ, IntervalIntegrable (fun u : ℝ => (Real.exp (u * logL s) - 1) / s)
      MeasureTheory.volume 0 1 := fun s =>
    (by fun_prop : Continuous fun u : ℝ => (Real.exp (u * logL s) - 1) / s).intervalIntegrable 0 1
  have := intervalIntegral.integral_mono_on (by norm_num) (hi s₁) (hi s₂)
    (fun u hu => kernel_slope hu.1 h0 h12 h1)
  linarith

/-! ## Nonnegative nondecreasing functions on `(0, r]` -/

/-- Nonnegative and nondecreasing on `(0, r]`. -/
def PM (r : ℝ) (f : ℝ → ℝ) : Prop := (∀ t ∈ Ioc 0 r, 0 ≤ f t) ∧ MonotoneOn f (Ioc 0 r)
/-- Positive and nonincreasing on `(0, r]`. -/
def PA (r : ℝ) (f : ℝ → ℝ) : Prop := (∀ t ∈ Ioc 0 r, 0 < f t) ∧ AntitoneOn f (Ioc 0 r)

section Algebra
variable {r : ℝ} {f g : ℝ → ℝ}

theorem pm_congr (hf : PM r f) (h : ∀ t ∈ Ioc 0 r, f t = g t) : PM r g :=
  ⟨fun t ht => h t ht ▸ hf.1 t ht, fun a ha b hb hab => by
    rw [← h a ha, ← h b hb]; exact hf.2 ha hb hab⟩

theorem pa_congr (hf : PA r f) (h : ∀ t ∈ Ioc 0 r, f t = g t) : PA r g :=
  ⟨fun t ht => h t ht ▸ hf.1 t ht, fun a ha b hb hab => by
    rw [← h a ha, ← h b hb]; exact hf.2 ha hb hab⟩

theorem pm_const {c : ℝ} (hc : 0 ≤ c) : PM r (fun _ => c) :=
  ⟨fun _ _ => hc, fun _ _ _ _ _ => le_rfl⟩

theorem pm_id : PM r (fun t => t) := ⟨fun _ ht => ht.1.le, fun _ _ _ _ h => h⟩

theorem pm_add (hf : PM r f) (hg : PM r g) : PM r (fun t => f t + g t) :=
  ⟨fun t ht => add_nonneg (hf.1 t ht) (hg.1 t ht),
    fun _ ha _ hb hab => add_le_add (hf.2 ha hb hab) (hg.2 ha hb hab)⟩

theorem pm_mul (hf : PM r f) (hg : PM r g) : PM r (fun t => f t * g t) :=
  ⟨fun t ht => mul_nonneg (hf.1 t ht) (hg.1 t ht),
    fun a ha b hb hab => mul_le_mul (hf.2 ha hb hab) (hg.2 ha hb hab) (hg.1 a ha) (hf.1 b hb)⟩

theorem pm_max (hf : PM r f) (hg : PM r g) : PM r (fun t => max (f t) (g t)) :=
  ⟨fun t ht => le_max_of_le_left (hf.1 t ht), hf.2.max hg.2⟩

theorem pm_inv (hg : PA r g) : PM r (fun t => (g t)⁻¹) :=
  ⟨fun t ht => (inv_pos.mpr (hg.1 t ht)).le, fun a ha b hb hab =>
    inv_anti₀ (hg.1 b hb) (hg.2 ha hb hab)⟩

theorem pm_div (hf : PM r f) (hg : PA r g) : PM r (fun t => f t / g t) :=
  pm_congr (pm_mul hf (pm_inv hg)) (fun t _ => (div_eq_mul_inv _ _).symm)

theorem pa_const {c : ℝ} (hc : 0 < c) : PA r (fun _ => c) :=
  ⟨fun _ _ => hc, fun _ _ _ _ _ => le_rfl⟩

theorem pa_mul (hf : PA r f) (hg : PA r g) : PA r (fun t => f t * g t) :=
  ⟨fun t ht => mul_pos (hf.1 t ht) (hg.1 t ht),
    fun a ha b hb hab => mul_le_mul (hf.2 ha hb hab) (hg.2 ha hb hab) (hg.1 b hb).le (hf.1 a ha).le⟩

theorem pa_const_mul {c : ℝ} (hc : 0 < c) (hg : PA r g) : PA r (fun t => c * g t) :=
  ⟨fun t ht => mul_pos hc (hg.1 t ht),
    fun _ ha _ hb hab => mul_le_mul_of_nonneg_left (hg.2 ha hb hab) hc.le⟩

theorem pa_sqrt (hg : PA r g) : PA r (fun t => √(g t)) :=
  ⟨fun t ht => Real.sqrt_pos.mpr (hg.1 t ht),
    fun _ ha _ hb hab => Real.sqrt_le_sqrt (hg.2 ha hb hab)⟩

theorem pm_sum {ι : Type*} (s : Finset ι) {q : ι → ℝ → ℝ} (hq : ∀ j, PM r (q j)) :
    PM r (fun t => ∑ j ∈ s, q j t) :=
  ⟨fun t ht => Finset.sum_nonneg fun j _ => (hq j).1 t ht,
    fun _ ha _ hb hab => Finset.sum_le_sum fun j _ => (hq j).2 ha hb hab⟩
end Algebra

/-! ## The literal source quantities -/

/-- Fixed nonnegative inputs of the uniform quartic budget. `Lam` is the upper value
`Λ_+` for `λ_B`; `P4` is the certified upper for the six raw quartic terms over `t^4`. -/
structure Inputs where
  (S Lam Du Mu Uu Rphi Pphi Z e g0 rchi Cchi dpsi ell0 P0 dm P4 : ℝ)

namespace Inputs
variable (I : Inputs)

def k (t : ℝ) : ℝ := I.S * t
def csT (t : ℝ) : ℝ := cs (I.k t ^ 2)
def alpha (t : ℝ) : ℝ := (1 - I.k t) / (1 + I.k t)
def ak (t : ℝ) : ℝ := 2 * I.k t / (1 - I.k t)
def Ck (t : ℝ) : ℝ := I.csT t - 2 + I.csT t * I.k t ^ 2
def beta (t : ℝ) : ℝ := betaS (I.k t ^ 2)
def theta (t : ℝ) : ℝ := max (I.ak t) (max ((I.csT t - 2) / 2) ((2 - I.beta t) / 2))
def Tpsi (t : ℝ) : ℝ := I.ak t * I.S * t ^ 2 / √8 + I.Ck t * I.S * t ^ 2 / (2 * √2)
def p (t : ℝ) : ℝ := I.Tpsi t / t ^ 3
def gpsi : ℝ := I.S / √8
def dPhi : ℝ := I.Z + (1 / √(1 - I.e ^ 2) - 1) * √I.Rphi
def etap : ℝ := I.e / √(1 - I.e ^ 2) + √3 * I.e ^ 2 / (2 * (1 - I.e ^ 2))
def F (a b : ℝ) : ℝ := 2 * (a * √I.Rphi * I.Z + b * √3 * I.e) + a * I.Z ^ 2 + b * I.e ^ 2 +
  I.e ^ 2 / (1 - I.e ^ 2) * (a * I.Rphi + 3 * b)
def dW (t : ℝ) : ℝ := 2 * √(3 * I.Pphi * I.Mu) + t * √(I.Uu * I.Mu) +
  I.S ^ 2 * t * (6 * I.Pphi + 2 * I.Uu * t ^ 2) * √(4 * π)
def gchi (t : ℝ) : ℝ := I.g0 + I.rchi * √(4 * π) / √8 + t * I.dW t / √8
def nchi (t : ℝ) : ℝ := I.Cchi * √(4 * π) + t * I.dW t / 2
def Tchi (t : ℝ) : ℝ := I.ak t * I.gchi t + I.Ck t * I.nchi t / √2
def Lres : ℝ := I.ell0 + 2 * I.dpsi * √(4 * π)
def HS (t : ℝ) : ℝ := I.Lres + 2 * I.theta t * I.S / √(2 * I.alpha t * I.beta t) +
  2 * I.S ^ 3 * t ^ 2 / I.beta t
def CPhi : ℝ := 4 * I.S ^ 3 * √(I.Rphi * I.Du) + 2 * I.S ^ 4 * I.Rphi +
  6 * I.Lam * (I.S ^ 2 / 2 + I.dpsi) * I.P0
def R5 (t : ℝ) : ℝ := 2 * I.S ^ 5 * t * (3 * I.Lam + t ^ 2 * I.Du) / (1 - I.k t)
def B0 (t : ℝ) : ℝ := I.Lam * I.S ^ 2 * (I.csT t - 2) * (3 + t ^ 2 * I.Mu) / (2 * t ^ 2)
def J0 (t : ℝ) : ℝ := I.p t / √(I.alpha t * I.beta t) + I.S ^ 3 * t / I.beta t

/-- The eighteen row majorants `q_j(t)` of the table, in order. -/
def q : Fin 18 → ℝ → ℝ := ![
  fun _ => I.P4,
  fun _ => 4 * I.S ^ 3 * I.dPhi * √I.Du,
  fun _ => I.F (2 * I.S ^ 4) 0,
  fun t => 4 * I.S ^ 4 * √(3 * I.Lam * I.Du) * t,
  fun t => 2 * I.S ^ 4 * I.Du * t ^ 2,
  fun t => I.R5 t,
  fun _ => 2 * I.Lam * I.dpsi * I.Mu,
  fun _ => 6 * I.Lam * I.dpsi * I.Pphi,
  fun _ => I.dm * (1 + I.dm) * I.CPhi,
  fun t => 2 * I.S ^ 3 * I.Du * t,
  fun t => 2 * I.Lam * I.S ^ 4 * √(3 * I.Mu) * t,
  fun t => I.Lam * I.S ^ 4 * I.Mu * t ^ 2,
  fun t => 4 * I.Lam * I.S * I.gpsi * I.dW t / √8,
  fun t => 4 * I.Lam * I.S ^ 2 * I.gpsi * I.gchi t / (1 - I.k t),
  fun t => I.B0 t,
  fun t => 2 * I.Lam * I.p t * (I.Tchi t / t) / I.alpha t,
  fun t => 4 * I.Lam * I.etap * √I.Uu * I.J0 t,
  fun t => I.Lam * (3 + t ^ 2 * I.Mu) * I.HS t ^ 2 / (4 * π - t ^ 2)]

/-- `Q(t) = ∑_{j=1}^{18} q_j(t)`. -/
def Q (t : ℝ) : ℝ := ∑ j, I.q j t

/-- Standing sign and range conditions on `(0, r]`. -/
def Valid (r : ℝ) : Prop :=
  0 < I.S ∧ 0 < r ∧ I.S * r < 1 ∧ r ^ 2 < 4 * π ∧ I.e ^ 2 < 1 ∧
  0 ≤ I.Lam ∧ 0 ≤ I.Du ∧ 0 ≤ I.Mu ∧ 0 ≤ I.Uu ∧ 0 ≤ I.Rphi ∧ 0 ≤ I.Pphi ∧ 0 ≤ I.Z ∧
  0 ≤ I.e ∧ 0 ≤ I.g0 ∧ 0 ≤ I.rchi ∧ 0 ≤ I.Cchi ∧ 0 ≤ I.dpsi ∧ 0 ≤ I.ell0 ∧ 0 ≤ I.P0 ∧
  0 ≤ I.dm ∧ 0 ≤ I.P4

end Inputs

namespace Inputs
variable (I : Inputs) {r : ℝ}

section Valid
variable {I} (hV : I.Valid r)
include hV

theorem k_mem {t : ℝ} (ht : t ∈ Ioc 0 r) : 0 < I.k t ∧ I.k t < 1 := by
  obtain ⟨hS, -, hSr, -⟩ := id hV
  refine ⟨mul_pos hS ht.1, lt_of_le_of_lt ?_ hSr⟩
  exact mul_le_mul_of_nonneg_left ht.2 hS.le

theorem pm_k : PM r I.k := by
  obtain ⟨hS, -⟩ := id hV
  exact ⟨fun t ht => (k_mem hV ht).1.le, fun a _ b _ hab => mul_le_mul_of_nonneg_left hab hS.le⟩

theorem pm_ksq : PM r (fun t => I.k t ^ 2) :=
  pm_congr (pm_mul (pm_k hV) (pm_k hV)) (fun t _ => (sq _).symm)

theorem pa_omk : PA r (fun t => 1 - I.k t) :=
  ⟨fun t ht => by linarith [(k_mem hV ht).2], fun a ha b hb hab => by
    linarith [(pm_k hV).2 ha hb hab]⟩

theorem pa_opk : PM r (fun t => 1 + I.k t) := pm_add (pm_const zero_le_one) (pm_k hV)

theorem pa_alpha : PA r I.alpha := by
  refine ⟨fun t ht => ?_, fun a ha b hb hab => ?_⟩
  · have := k_mem hV ht; exact div_pos (by linarith) (by linarith)
  · have ka := k_mem hV ha; have kb := k_mem hV hb
    have hk := (pm_k hV).2 ha hb hab
    simp only [alpha]
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith

theorem pm_ak : PM r I.ak :=
  pm_div (pm_mul (pm_const (by norm_num : (0:ℝ) ≤ 2)) (pm_k hV)) (pa_omk hV)

theorem pm_akdiv : PM r (fun t => I.ak t / t) := by
  obtain ⟨hS, -⟩ := id hV
  refine pm_congr (pm_div (pm_const (by positivity : (0:ℝ) ≤ 2 * I.S)) (pa_omk hV)) ?_
  intro t ht
  have := k_mem hV ht
  simp only [ak, k]
  field_simp [ht.1.ne']

theorem csT_ge {t : ℝ} (ht : t ∈ Ioc 0 r) : 2 ≤ I.csT t := by
  have := k_mem hV ht
  exact two_le_cs (pow_pos this.1 2) (by nlinarith)

theorem pm_csT : PM r I.csT := by
  refine ⟨fun t ht => by linarith [csT_ge hV ht], fun a ha b hb hab => ?_⟩
  have ka := k_mem hV ha; have kb := k_mem hV hb
  exact cs_mono (pow_pos ka.1 2) (by nlinarith [(pm_k hV).2 ha hb hab]) (by nlinarith)

theorem pm_csm2 : PM r (fun t => I.csT t - 2) :=
  ⟨fun t ht => by linarith [csT_ge hV ht], fun a ha b hb hab => by
    linarith [(pm_csT hV).2 ha hb hab]⟩

theorem pm_csq : PM r (fun t => (I.csT t - 2) / t ^ 2) := by
  have hS := hV.1
  refine ⟨fun t ht => div_nonneg (by linarith [csT_ge hV ht]) (by positivity),
    fun a ha b hb hab => ?_⟩
  have ka := k_mem hV ha; have kb := k_mem hV hb
  have hm := cs_sub_div_mono (s₁ := I.k a ^ 2) (s₂ := I.k b ^ 2) (pow_pos ka.1 2)
    (by nlinarith [(pm_k hV).2 ha hb hab]) (by nlinarith)
  have e : ∀ t, t ∈ Ioc 0 r → (I.csT t - 2) / t ^ 2 = I.S ^ 2 * ((cs (I.k t ^ 2) - 2) / I.k t ^ 2) := by
    intro t ht
    simp only [csT, k]
    field_simp [ht.1.ne', hS.ne']
  show (I.csT a - 2) / a ^ 2 ≤ (I.csT b - 2) / b ^ 2
  rw [e a ha, e b hb]
  exact mul_le_mul_of_nonneg_left hm (by positivity)

theorem pa_beta : PA r I.beta := by
  refine ⟨fun t ht => ?_, fun a ha b hb hab => ?_⟩
  · have := k_mem hV ht; exact betaS_pos (pow_pos this.1 2) (by nlinarith)
  · have ka := k_mem hV ha; have kb := k_mem hV hb
    exact betaS_anti (pow_pos ka.1 2) (by nlinarith [(pm_k hV).2 ha hb hab]) (by nlinarith)

theorem pm_twomb : PM r (fun t => (2 - I.beta t) / 2) := by
  refine ⟨fun t ht => ?_, fun a ha b hb hab => ?_⟩
  · have := k_mem hV ht
    have := betaS_le_two (s := I.k t ^ 2) (pow_pos (k_mem hV ht).1 2) (by nlinarith)
    simp only [beta]; linarith
  · linarith [(pa_beta hV).2 ha hb hab]

theorem pm_Ck : PM r I.Ck :=
  pm_add (pm_csm2 hV) (pm_mul (pm_csT hV) (pm_ksq hV))

theorem pm_Ckdiv : PM r (fun t => I.Ck t / t) := by
  have hS := hV.1
  refine pm_congr (pm_add (pm_mul (pm_csq hV) pm_id)
    (pm_mul (pm_mul (pm_csT hV) (pm_const (by positivity : (0:ℝ) ≤ I.S ^ 2))) pm_id)) ?_
  intro t ht
  simp only [Ck, k]
  field_simp [ht.1.ne']

theorem pm_theta : PM r I.theta :=
  pm_max (pm_ak hV) (pm_max (pm_div (pm_csm2 hV) (pa_const (by norm_num))) (pm_twomb hV))

theorem pm_p : PM r I.p := by
  have hS := hV.1
  refine pm_congr (pm_add (pm_mul (pm_akdiv hV) (pm_const (by positivity : (0:ℝ) ≤ I.S / √8)))
    (pm_mul (pm_Ckdiv hV) (pm_const (by positivity : (0:ℝ) ≤ I.S / (2 * √2))))) ?_
  intro t ht
  simp only [p, Tpsi]
  field_simp [ht.1.ne']

theorem pa_ab : PA r (fun t => I.alpha t * I.beta t) := pa_mul (pa_alpha hV) (pa_beta hV)

omit hV in
theorem pm_tsq : PM r (fun t => t ^ 2) := pm_congr (pm_mul pm_id pm_id) (fun t _ => (sq t).symm)

theorem pm_dW : PM r I.dW := by
  obtain ⟨hS, -, -, -, -, hL, hDu, hMu, hUu, hR, hP, -⟩ := id hV
  refine pm_add (pm_add (pm_const (by positivity)) (pm_mul pm_id (pm_const (by positivity))))
    (pm_mul (pm_mul (pm_mul (pm_const (by positivity)) pm_id)
      (pm_add (pm_const (by positivity)) (pm_mul (pm_const (by positivity)) pm_tsq)))
      (pm_const (by positivity)))

theorem pm_gchi : PM r I.gchi := by
  obtain ⟨hS, -, -, -, -, -, -, -, -, -, -, -, -, hg0, hrc, -⟩ := id hV
  exact pm_add (pm_const (by positivity))
    (pm_div (pm_mul pm_id (pm_dW hV)) (pa_const (by positivity)))

theorem pm_nchi : PM r I.nchi := by
  obtain ⟨hS, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hCc, -⟩ := id hV
  exact pm_add (pm_const (by positivity))
    (pm_div (pm_mul pm_id (pm_dW hV)) (pa_const (by norm_num)))

theorem pm_Tchidiv : PM r (fun t => I.Tchi t / t) := by
  refine pm_congr (pm_add (pm_mul (pm_akdiv hV) (pm_gchi hV))
    (pm_div (pm_mul (pm_Ckdiv hV) (pm_nchi hV)) (pa_const (by positivity : (0:ℝ) < √2)))) ?_
  intro t ht
  simp only [Tchi]
  field_simp [ht.1.ne']

theorem pm_HS : PM r I.HS := by
  obtain ⟨hS, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hdp, hell, -⟩ := id hV
  refine pm_add (pm_add (pm_const (by simp only [Lres]; positivity))
    (pm_div (pm_mul (pm_mul (pm_const (by norm_num : (0:ℝ) ≤ 2)) (pm_theta hV))
      (pm_const hS.le)) (pa_sqrt (pa_const_mul (by norm_num : (0:ℝ) < 2) (pa_ab hV)) |> fun h =>
        pa_congr h (fun t _ => by ring_nf))))
    (pm_div (pm_mul (pm_const (by positivity)) pm_tsq) (pa_beta hV))

theorem pa_fourpi : PA r (fun t => 4 * π - t ^ 2) := by
  obtain ⟨-, -, -, hr4, -⟩ := id hV
  refine ⟨fun t ht => ?_, fun a ha b hb hab => ?_⟩
  · nlinarith [ht.1, ht.2]
  · nlinarith [ha.1, hb.1]

theorem dPhi_nonneg : 0 ≤ I.dPhi := by
  obtain ⟨-, -, -, -, he1, -, -, -, -, hR, -, hZ, -⟩ := id hV
  have h1 : √(1 - I.e ^ 2) ≤ 1 := Real.sqrt_le_one.mpr (by nlinarith [sq_nonneg I.e])
  have h0 : 0 < √(1 - I.e ^ 2) := Real.sqrt_pos.mpr (by linarith)
  have : 1 ≤ 1 / √(1 - I.e ^ 2) := by rw [le_div_iff₀ h0]; linarith
  simp only [dPhi]
  have := mul_nonneg (sub_nonneg.mpr this) (Real.sqrt_nonneg I.Rphi)
  linarith

theorem etap_nonneg : 0 ≤ I.etap := by
  obtain ⟨-, -, -, -, he1, -, -, -, -, -, -, -, he, -⟩ := id hV
  have : 0 < 1 - I.e ^ 2 := by linarith
  simp only [etap]; positivity

theorem F_nonneg : 0 ≤ I.F (2 * I.S ^ 4) 0 := by
  obtain ⟨hS, -, -, -, he1, -, -, -, -, hR, -, hZ, he, -⟩ := id hV
  have : 0 < 1 - I.e ^ 2 := by linarith
  simp only [F]; positivity

theorem CPhi_nonneg : 0 ≤ I.CPhi := by
  obtain ⟨hS, -, -, -, -, hL, hDu, -, -, hR, -, -, -, -, -, -, hdp, -, hP0, -⟩ := id hV
  simp only [CPhi]; positivity

theorem pm_q : ∀ j, PM r (I.q j) := by
  obtain ⟨hS, -, -, -, -, hL, hDu, hMu, hUu, hR, hP, hZ, he, hg0, hrc, hCc, hdp, hell, hP0,
    hdm, hP4⟩ := id hV
  have hg : 0 ≤ I.gpsi := by simp only [gpsi]; positivity
  intro j
  fin_cases j
  · exact pm_const hP4
  · exact pm_const (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hS.le 3))
      (dPhi_nonneg hV)) (Real.sqrt_nonneg _))
  · exact pm_const (F_nonneg hV)
  · exact pm_mul (pm_const (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hS.le 4))
      (Real.sqrt_nonneg _))) pm_id
  · exact pm_mul (pm_const (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hS.le 4)) hDu)) pm_tsq
  · exact pm_div (pm_mul (pm_mul (pm_const (mul_nonneg (by norm_num) (pow_nonneg hS.le 5))) pm_id)
      (pm_add (pm_const (mul_nonneg (by norm_num) hL)) (pm_mul pm_tsq (pm_const hDu)))) (pa_omk hV)
  · exact pm_const (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hL) hdp) hMu)
  · exact pm_const (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hL) hdp) hP)
  · exact pm_const (mul_nonneg (mul_nonneg hdm (by linarith)) (CPhi_nonneg hV))
  · exact pm_mul (pm_const (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hS.le 3)) hDu)) pm_id
  · exact pm_mul (pm_const (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hL)
      (pow_nonneg hS.le 4)) (Real.sqrt_nonneg _))) pm_id
  · exact pm_mul (pm_const (mul_nonneg (mul_nonneg hL (pow_nonneg hS.le 4)) hMu)) pm_tsq
  · exact pm_div (pm_mul (pm_const (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hL) hS.le) hg))
      (pm_dW hV)) (pa_const (by positivity))
  · exact pm_div (pm_mul (pm_const (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hL)
      (pow_nonneg hS.le 2)) hg)) (pm_gchi hV)) (pa_omk hV)
  · refine pm_congr (pm_mul (pm_mul (pm_const (div_nonneg (mul_nonneg hL (pow_nonneg hS.le 2))
      (by norm_num) : (0:ℝ) ≤ I.Lam * I.S ^ 2 / 2))
      (pm_csq hV)) (pm_add (pm_const (by norm_num : (0:ℝ) ≤ 3)) (pm_mul pm_tsq (pm_const hMu)))) ?_
    intro t ht
    show _ = I.B0 t
    simp only [B0]
    field_simp [ht.1.ne']
  · exact pm_div (pm_mul (pm_mul (pm_const (mul_nonneg (by norm_num) hL)) (pm_p hV))
      (pm_Tchidiv hV)) (pa_alpha hV)
  · exact pm_mul (pm_const (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hL) (etap_nonneg hV))
      (Real.sqrt_nonneg _)))
      (pm_add (pm_div (pm_p hV) (pa_sqrt (pa_ab hV)))
        (pm_div (pm_mul (pm_const (pow_nonneg hS.le 3)) pm_id) (pa_beta hV)))
  · exact pm_div (pm_mul (pm_mul (pm_const hL) (pm_add (pm_const (by norm_num))
      (pm_mul pm_tsq (pm_const hMu)))) (pm_congr (pm_mul (pm_HS hV) (pm_HS hV))
        (fun t _ => (sq _).symm))) (pa_fourpi hV)

theorem pm_Q : PM r I.Q := pm_sum Finset.univ (pm_q hV)

/-- The source's monotonicity claim: `0 ≤ Q(t) ≤ Q(r)` for `0 < t ≤ r`. -/
theorem Q_le_endpoint : ∀ t ∈ Ioc 0 r, 0 ≤ I.Q t ∧ I.Q t ≤ I.Q r := by
  intro t ht
  have hr : r ∈ Ioc 0 r := ⟨lt_of_lt_of_le ht.1 ht.2, le_rfl⟩
  exact ⟨(pm_Q hV).1 t ht, (pm_Q hV).2 ht hr ht.2⟩
end Valid

/-- The printed endpoint uppers `U_j` of the table. -/
def U : Fin 18 → ℝ := ![695613203 / 10 ^ 9, 142043484 / 10 ^ 10, 124864244 / 10 ^ 10,
  6359500393 / 10 ^ 10, 491687249 / 10 ^ 10, 330651202 / 10 ^ 9, 1484620521 / 10 ^ 12,
  297931183 / 10 ^ 11, 430703243 / 10 ^ 17, 362265294 / 10 ^ 9, 2155750328 / 10 ^ 10,
  112998319 / 10 ^ 10, 137064408 / 10 ^ 8, 251149496 / 10 ^ 9, 5278510102 / 10 ^ 10,
  124236430 / 10 ^ 8, 239820186 / 10 ^ 10, 459037425 / 10 ^ 9]

theorem U_sum : ∑ j, U j = 620670636715803243 / 10 ^ 17 := by
  simp only [U, Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero,
    Matrix.cons_val_succ]
  norm_num

/-- Exact form of the conclusion of the uniform quartic budget from the eighteen row
endpoint hypotheses `q_j(r) ≤ U_j`, which remain named inputs. -/
theorem Q_printed (hV : I.Valid r) (hU : ∀ j, I.q j r ≤ U j) :
    MonotoneOn I.Q (Ioc 0 r) ∧ 0 ≤ I.Q r ∧
    ∀ t ∈ Ioc 0 r, 0 ≤ I.Q t ∧ I.Q t ≤ I.Q r ∧
      I.Q r ≤ 620670636715803243 / 10 ^ 17 ∧ I.Q r < 6207 / 1000 := by
  have hQr : I.Q r ≤ 620670636715803243 / 10 ^ 17 := by
    rw [← U_sum]; exact Finset.sum_le_sum fun j _ => hU j
  have hr : r ∈ Ioc 0 r := ⟨hV.2.1, le_rfl⟩
  refine ⟨(pm_Q hV).2, (pm_Q hV).1 r hr, fun t ht => ⟨(Q_le_endpoint hV t ht).1,
    (Q_le_endpoint hV t ht).2, hQr, by linarith⟩⟩
end Inputs

/-- Nonvacuous instance data: `S = 1/2`, `Λ_+ = 4`, `D_u = M_u = 1`, other inputs zero. -/
def exampleInputs : Inputs := ⟨1/2, 4, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

theorem example_valid : exampleInputs.Valid (2483 / 10000) := by
  refine ⟨by norm_num [exampleInputs], by norm_num, by norm_num [exampleInputs], ?_,
    by norm_num [exampleInputs], by norm_num [exampleInputs], by norm_num [exampleInputs],
    by norm_num [exampleInputs], by norm_num [exampleInputs], by norm_num [exampleInputs],
    by norm_num [exampleInputs], by norm_num [exampleInputs], by norm_num [exampleInputs],
    by norm_num [exampleInputs], by norm_num [exampleInputs], by norm_num [exampleInputs],
    by norm_num [exampleInputs], by norm_num [exampleInputs], by norm_num [exampleInputs],
    by norm_num [exampleInputs], by norm_num [exampleInputs]⟩
  nlinarith [Real.two_le_pi]

theorem example_monotone : MonotoneOn exampleInputs.Q (Ioc 0 (2483 / 10000)) :=
  (Inputs.pm_Q example_valid).2
end Bolza.QuarticBudgetMonotone

run_cmd do
  for n in [``Bolza.QuarticBudgetMonotone.cs_mono,
      ``Bolza.QuarticBudgetMonotone.two_le_cs,
      ``Bolza.QuarticBudgetMonotone.betaS_anti,
      ``Bolza.QuarticBudgetMonotone.cs_sub_div_mono,
      ``Bolza.QuarticBudgetMonotone.Inputs.pm_q,
      ``Bolza.QuarticBudgetMonotone.Inputs.Q_le_endpoint,
      ``Bolza.QuarticBudgetMonotone.Inputs.U_sum,
      ``Bolza.QuarticBudgetMonotone.Inputs.Q_printed,
      ``Bolza.QuarticBudgetMonotone.example_valid,
      ``Bolza.QuarticBudgetMonotone.example_monotone] do
    let info ← Lean.getConstInfo n
    if info.type.hasSorry then Lean.throwError m!"{n}: recovery in TYPE"
    if let some value := info.value? then
      if value.hasSorry then Lean.throwError m!"{n}: recovery in VALUE"
#check @Bolza.QuarticBudgetMonotone.Inputs.Q_printed
#print axioms Bolza.QuarticBudgetMonotone.cs_mono
#print axioms Bolza.QuarticBudgetMonotone.two_le_cs
#print axioms Bolza.QuarticBudgetMonotone.betaS_anti
#print axioms Bolza.QuarticBudgetMonotone.cs_sub_div_mono
#print axioms Bolza.QuarticBudgetMonotone.Inputs.pm_q
#print axioms Bolza.QuarticBudgetMonotone.Inputs.Q_le_endpoint
#print axioms Bolza.QuarticBudgetMonotone.Inputs.U_sum
#print axioms Bolza.QuarticBudgetMonotone.Inputs.Q_printed
#print axioms Bolza.QuarticBudgetMonotone.example_valid
#print axioms Bolza.QuarticBudgetMonotone.example_monotone
