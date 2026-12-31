/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! From the row inequalities of the trial to the six fields of `SignedAssembly.RemainingBounds`.
Each `*_row` theorem reads the conclusion of a transfer theorem (`energy_error`, `mass_error`, `square_diff_norm`,
`corrector_diff_norm`, `square_diff_energy`, `q1_error`) and the errors of `exists_frame_with_axis_errors`.
`integral_of_scaled` and `integral_of_cycle` go from the raw cyclic averages to the trial rows. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.KYBall.FrameTransferClose

open MeasureTheory
open scoped BigOperators

/-- The cap of `S` in `Inputs.Bounds.beltrami`. -/
def cap : ℝ := 2 * (0.378 : ℝ) ^ 2

private theorem sqrt_le_of_sq {x b : ℝ} (hb : 0 ≤ b) (h : x ≤ b ^ 2) : √x ≤ b :=
  (Real.sqrt_le_sqrt h).trans_eq (Real.sqrt_sq hb)

section Raw
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- A raw density is a constant times the density of the normalized trial. -/
theorem integral_of_scaled {raw w : X → ℝ} {k : ℝ} (hk : k ≠ 0) (h : raw =ᵐ[μ] fun p => k * w p) :
    ∫ p, w p ∂μ = (∫ p, raw p ∂μ) / k := by
  rw [integral_congr_ae h, integral_const_mul, mul_div_cancel_left₀ _ hk]

/-- The cyclic average has the integral of each of its three terms, if a measure-preserving map moves the terms in a cycle.
The index `i + 2` is that of `hcycle` in `SignedAlphaCyclic.integral_density_eq_entry`. -/
theorem integral_of_cycle {f : Fin 3 → X → ℝ} (hf : ∀ i, Integrable (f i) μ) (T : X ≃ᵐ X) (hT : MeasurePreserving T μ μ)
    (h : ∀ i, (fun p => f i (T p)) =ᵐ[μ] f (i + 2)) (i : Fin 3) :
    ∫ p, f i p ∂μ = ∫ p, (∑ j, f j p) / 3 ∂μ := by
  have step (i : Fin 3) : ∫ p, f (i + 2) p ∂μ = ∫ p, f i p ∂μ := by
    rw [← integral_congr_ae (h i)]
    exact hT.integral_comp' (f i)
  have h0 := step 0
  have h1 := step 1
  rw [integral_div, integral_finsetSum _ fun j _ => hf j, Fin.sum_univ_three]
  simp only [Fin.isValue, zero_add, show (1 : Fin 3) + 2 = 0 from rfl] at h0 h1
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] <;> linarith

end Raw

section L2
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- The formula of `Inputs.l2` and `NativeDiskTransfer.nativeL2`. -/
def l2 (μ : Measure X) (f : X → ℝ) : ℝ := √(∫ p, f p ^ 2 ∂μ)

theorem l2_eq_norm {f : X → ℝ} (hf : MemLp f 2 μ) : l2 μ f = ‖hf.toLp f‖ := by
  have h : ∫ p, f p ^ 2 ∂μ = ‖hf.toLp f‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp] with p hp
    rw [hp, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
  rw [l2, h, Real.sqrt_sq (norm_nonneg _)]

theorem l2_sq (f : X → ℝ) : l2 μ f ^ 2 = ∫ p, f p ^ 2 ∂μ :=
  Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)

theorem l2_le {f g : X → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    l2 μ f ≤ l2 μ g + l2 μ (fun p => f p - g p) := by
  have e : l2 μ (fun p => f p - g p) = ‖hf.toLp f - hg.toLp g‖ := by
    rw [← MemLp.toLp_sub]
    exact l2_eq_norm (hf.sub hg)
  rw [e, l2_eq_norm hf, l2_eq_norm hg]
  linarith [norm_sub_norm_le (hf.toLp f) (hg.toLp g)]

theorem l2_symm (f g : X → ℝ) : l2 μ (fun p => f p - g p) = l2 μ (fun p => g p - f p) := by
  unfold l2
  congr 2
  funext p
  ring

theorem l2_sum_le {f : Fin 3 → X → ℝ} (hf : ∀ i, MemLp (f i) 2 μ) :
    l2 μ (fun p => ∑ i, f i p) ≤ ∑ i, l2 μ (f i) := by
  have h : MemLp (fun p => ∑ i, f i p) 2 μ := memLp_finsetSum _ fun i _ => hf i
  have e : h.toLp _ = ∑ i, (hf i).toLp (f i) := by
    simp only [Fin.sum_univ_three]
    rw [← MemLp.toLp_add, ← MemLp.toLp_add]
    apply MemLp.toLp_congr
    exact Filter.Eventually.of_forall fun p => by simp
  rw [l2_eq_norm h, e]
  exact (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun i _ => (l2_eq_norm (hf i)).symm)

/-- `∫ F = 3` and area `4π` give the form of `centered_mass_square`. -/
theorem centered_square {F : X → ℝ} (hF : Integrable F μ) (hF2 : Integrable (fun p => F p ^ 2) μ) (h1 : Integrable (fun _ => (1 : ℝ)) μ)
    (hArea : ∫ _, (1 : ℝ) ∂μ = 4 * Real.pi) (hMean : ∫ p, F p ∂μ = 3) :
    ∫ p, (F p - 3 / (4 * Real.pi)) ^ 2 ∂μ = ∫ p, F p ^ 2 ∂μ - 9 / (4 * Real.pi) := by
  have e : (fun p => (F p - 3 / (4 * Real.pi)) ^ 2) =
      fun p => (F p ^ 2 - 2 * (3 / (4 * Real.pi)) * F p) + (3 / (4 * Real.pi)) ^ 2 * 1 := by
    funext p
    ring
  have i1 : ∫ p, (F p ^ 2 - 2 * (3 / (4 * Real.pi)) * F p) ∂μ = ∫ p, F p ^ 2 ∂μ - 2 * (3 / (4 * Real.pi)) * 3 := by
    rw [integral_sub hF2 (hF.const_mul _), integral_const_mul, hMean]
  have i2 := integral_add (f := fun p => F p ^ 2 - 2 * (3 / (4 * Real.pi)) * F p) (g := fun _ => (3 / (4 * Real.pi)) ^ 2 * 1)
    (hF2.sub (hF.const_mul _)) (h1.const_mul _)
  rw [e, i2, i1, integral_const_mul, hArea]
  field_simp
  ring

/-- Field `eigenNorm`. `hSq` is `square_diff_norm` with `B = 1.4143`, thus it needs `|φ i + t i| ≤ 1.4143`. -/
theorem eigenNorm_row {φ t : Fin 3 → X → ℝ} {a : ℝ}
    (hφ : MemLp (fun p => ∑ i, φ i p ^ 2 - a) 2 μ) (ht : MemLp (fun p => ∑ i, t i p ^ 2 - a) 2 μ)
    (hd : ∀ i, MemLp (fun p => φ i p ^ 2 - t i p ^ 2) 2 μ)
    (hSq : ∀ i, l2 μ (fun p => φ i p ^ 2 - t i p ^ 2) ≤ 1.4143 * l2 μ (fun p => φ i p - t i p))
    (hErr : ∀ i, l2 μ (fun p => φ i p - t i p) ≤ 25 / 1000000000)
    (hTrial : ∫ p, (∑ i, t i p ^ 2 - a) ^ 2 ∂μ < (0.1669 : ℝ) ^ 2) :
    l2 μ (fun p => ∑ i, φ i p ^ 2 - a) < 0.167 := by
  have h := l2_le hφ ht
  have e : (fun p => (∑ i, φ i p ^ 2 - a) - (∑ i, t i p ^ 2 - a)) = fun p => ∑ i, (φ i p ^ 2 - t i p ^ 2) := by
    funext p
    rw [Finset.sum_sub_distrib]
    ring
  rw [e] at h
  have hs := l2_sum_le hd
  rw [Fin.sum_univ_three] at hs
  have hT : l2 μ (fun p => ∑ i, t i p ^ 2 - a) ≤ 0.1669 := sqrt_le_of_sq (by norm_num) hTrial.le
  linarith [hSq 0, hSq 1, hSq 2, hErr 0, hErr 1, hErr 2]

/-- Field `correctorMass`. `hCor` is `corrector_diff_norm` with `B = 1.4143`. -/
theorem correctorMass_row {Z Zt : X → ℝ} (hZ : MemLp Z 2 μ) (hZt : MemLp Zt 2 μ) {e₁ e₂ : ℝ}
    (hCor : l2 μ (fun p => Z p - Zt p) ≤ 1.4143 * e₁ + 1.4143 * e₂) (h₁ : e₁ ≤ 25 / 1000000000) (h₂ : e₂ ≤ 25 / 1000000000)
    (hTrial : 0.3361 < ∫ p, Zt p ^ 2 ∂μ ∧ ∫ p, Zt p ^ 2 ∂μ < 0.3369) :
    0.336 < ∫ p, Z p ^ 2 ∂μ ∧ ∫ p, Z p ^ 2 ∂μ < 0.337 := by
  have a := l2_le hZ hZt
  have b := l2_le hZt hZ
  rw [l2_symm Zt Z] at b
  rw [← l2_sq] at hTrial ⊢
  have hz : 0 ≤ l2 μ Z := Real.sqrt_nonneg _
  have ht : 0 ≤ l2 μ Zt := Real.sqrt_nonneg _
  have hδ : l2 μ (fun p => Z p - Zt p) ≤ 1 / 10000000 := by linarith
  have hz1 : l2 μ Z ≤ 1 := by nlinarith
  have ht1 : l2 μ Zt ≤ 1 := by nlinarith
  constructor <;> nlinarith

end L2

section Weighted

/-- Field `energy`. `h` is `NativeTrialEnergyTransfer.energy_error` at `K = cap`. -/
theorem energy_row {D Dt : ℝ} {eφ et ed : Fin 3 → ℝ}
    (h : |D - Dt| ≤ (2 * cap / 3) * ∑ i, (√(eφ i) + √(et i)) * √(ed i))
    (hφ : ∀ i, eφ i ≤ 4) (ht : ∀ i, et i ≤ 4) (hd : ∀ i, ed i ≤ (7 / 100000000 : ℝ) ^ 2) (hTrial : Dt < 1.7789) :
    D < 1.779 := by
  have hs (i : Fin 3) : (√(eφ i) + √(et i)) * √(ed i) ≤ 4 * (7 / 100000000) := by
    have a := sqrt_le_of_sq (x := eφ i) (b := 2) (by norm_num) (by linarith [hφ i])
    have b := sqrt_le_of_sq (x := et i) (b := 2) (by norm_num) (by linarith [ht i])
    exact mul_le_mul (by linarith) (sqrt_le_of_sq (by norm_num) (hd i)) (Real.sqrt_nonneg _) (by norm_num)
  have hSum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hs i
  have := h.trans (mul_le_mul_of_nonneg_left hSum (by norm_num [cap]))
  norm_num [cap] at this
  linarith [(abs_le.mp this).2]

/-- Field `mass`. `h` is `NativeTrialMassTransfer.mass_error` at `K = cap`. -/
theorem mass_row {J Jt : ℝ} {nφ nt nd : Fin 3 → ℝ} (h : |J - Jt| ≤ (cap / 3) * ∑ i, (nφ i + nt i) * nd i)
    (hφ : ∀ i, nφ i = 1) (ht : ∀ i, nt i = 1) (hd : ∀ i, nd i ≤ 25 / 1000000000) (hTrial : Jt < 0.2424) :
    J < 0.2425 := by
  simp only [hφ, ht, Fin.sum_univ_three, cap] at h
  norm_num at h
  linarith [(abs_le.mp h).2, hd 0, hd 1, hd 2]

end Weighted

section Form
variable {H : Type*} [AddCommGroup H] [Module ℝ H] {E : LinearMap.BilinForm ℝ H}

theorem form_sq_le (hs : ∀ u v, E u v = E v u) (h0 : ∀ u, 0 ≤ E u u) (u v : H) : E u v ^ 2 ≤ E u u * E v v := by
  have h (x : ℝ) : 0 ≤ E v v * (x * x) + 2 * E u v * x + E u u := by
    have := h0 (u + x • v)
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hs v u] at this
    linarith
  have := discrim_le_zero h
  unfold discrim at this
  linarith

theorem sqrt_form_le (hs : ∀ u v, E u v = E v u) (h0 : ∀ u, 0 ≤ E u u) (u v : H) :
    √(E u u) ≤ √(E v v) + √(E (u - v) (u - v)) := by
  set w := u - v with hw
  have hu : u = v + w := by rw [hw]; abel
  have hc : E v w ≤ √(E v v) * √(E w w) := by
    rw [← Real.sqrt_mul (h0 v)]
    exact (le_abs_self _).trans (Real.abs_le_sqrt (form_sq_le hs h0 v w))
  apply Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  rw [hu]
  simp only [map_add, LinearMap.add_apply, hs w v]
  nlinarith [Real.sq_sqrt (h0 v), Real.sq_sqrt (h0 w)]

/-- The error of the corrector `φ_j² − φ_k²` in the energy norm. `h` is `square_diff_energy` with `B = 0.7072`, `ε = 1/10⁷`. -/
theorem corrector_energy_error (hs : ∀ u v, E u v = E v u) (h0 : ∀ u, 0 ≤ E u u) {a at' b bt : H} {ea et eb ebt : ℝ}
    (ha : √(E (a - at') (a - at')) ≤ 2 * 0.7072 * √ea + 2 * (1 / 10000000) * √et)
    (hb : √(E (b - bt) (b - bt)) ≤ 2 * 0.7072 * √eb + 2 * (1 / 10000000) * √ebt)
    (hea : ea ≤ (7 / 100000000 : ℝ) ^ 2) (heb : eb ≤ (7 / 100000000 : ℝ) ^ 2) (het : et ≤ 4) (hebt : ebt ≤ 4) :
    √(E ((a - b) - (at' - bt)) ((a - b) - (at' - bt))) ≤ 1 / 1000000 := by
  have h := sqrt_form_le hs h0 ((a - b) - (at' - bt)) (a - at')
  have e : (a - b) - (at' - bt) - (a - at') = -(b - bt) := by abel
  rw [e] at h
  simp only [map_neg, LinearMap.neg_apply, neg_neg] at h
  have h1 := sqrt_le_of_sq (by norm_num) hea
  have h2 := sqrt_le_of_sq (by norm_num) heb
  have h3 := sqrt_le_of_sq (x := et) (b := 2) (by norm_num) (by linarith)
  have h4 := sqrt_le_of_sq (x := ebt) (b := 2) (by norm_num) (by linarith)
  linarith

/-- Field `correctorEnergy`. -/
theorem correctorEnergy_row (hs : ∀ u v, E u v = E v u) (h0 : ∀ u, 0 ≤ E u u) {z zt : H}
    (hErr : √(E (z - zt) (z - zt)) ≤ 1 / 1000000) (hTrial : E zt zt < 2.7789) : E z z < 2.779 := by
  have h := sqrt_form_le hs h0 z zt
  have ht := sqrt_le_of_sq (x := E zt zt) (b := 1.66701) (by norm_num) (by norm_num at hTrial ⊢; linarith)
  have hz := Real.sq_sqrt (h0 z)
  have hzt := Real.sq_sqrt (h0 zt)
  nlinarith [Real.sqrt_nonneg (E z z), Real.sqrt_nonneg (E zt zt)]

/-- Field `mixed`. `h` is `NativeVariation.q1_error` with `k = 0.378`, `Eu = (7/10⁸)²` and `Ev = (1/10⁶)²`. -/
theorem mixed_row {b bt : ℝ} {t zt : H}
    (h : |b - bt| ≤ (2 * 0.378) * (√((7 / 100000000 : ℝ) ^ 2) * √(E zt zt) + √(E t t) * √((1 / 1000000 : ℝ) ^ 2) +
      √((7 / 100000000 : ℝ) ^ 2) * √((1 / 1000000 : ℝ) ^ 2)))
    (ht : E t t ≤ 4) (hzt : E zt zt < 2.7789) (hTrial : 1.8541 < bt) : 1.854 < b := by
  rw [Real.sqrt_sq (by norm_num), Real.sqrt_sq (by norm_num)] at h
  have h1 := sqrt_le_of_sq (x := E t t) (b := 2) (by norm_num) (by linarith)
  have h2 := sqrt_le_of_sq (x := E zt zt) (b := 2) (by norm_num) (by norm_num at hzt ⊢; linarith)
  linarith [(abs_le.mp h).1]

end Form

/-- The trial energy bound that the rows read, from the eigenvalue bound and the energy error. -/
theorem trial_energy_le {H : Type*} [AddCommGroup H] [Module ℝ H] {E : LinearMap.BilinForm ℝ H}
    (hs : ∀ u v, E u v = E v u) (h0 : ∀ u, 0 ≤ E u u) {φ t : H} (hφ : E φ φ ≤ 3.838887282)
    (hd : E (t - φ) (t - φ) ≤ (7 / 100000000 : ℝ) ^ 2) : E t t ≤ 4 := by
  have h := sqrt_form_le hs h0 t φ
  have a := sqrt_le_of_sq (x := E φ φ) (b := 1.96) (by norm_num) (by norm_num at hφ ⊢; linarith)
  have b := sqrt_le_of_sq (by norm_num) hd
  have := Real.sq_sqrt (h0 t)
  nlinarith [Real.sqrt_nonneg (E t t)]

/-- The two pointwise caps: `F < 1/2` gives `|φ i| ≤ 0.7072`, and the uniform error gives `|φ i + t i| ≤ 1.4143`. -/
theorem column_caps {φ t : Fin 3 → ℝ} (hF : ∑ i, φ i ^ 2 < 1 / 2) (hd : ∀ i, |φ i - t i| < 1 / 10000000) (i : Fin 3) :
    |φ i| ≤ 0.7072 ∧ |φ i + t i| ≤ 1.4143 := by
  have h1 : φ i ^ 2 ≤ ∑ j, φ j ^ 2 := Finset.single_le_sum (fun j _ => sq_nonneg (φ j)) (Finset.mem_univ i)
  have h2 : |φ i| ≤ 0.70711 := abs_le_of_sq_le_sq (by norm_num; linarith) (by norm_num)
  obtain ⟨a, b⟩ := abs_le.mp h2
  obtain ⟨c, d⟩ := abs_lt.mp (hd i)
  exact ⟨h2.trans (by norm_num), abs_le.mpr ⟨by linarith, by linarith⟩⟩

/-- **The six fields of `RemainingBounds`** from the trial rows, the errors of the frame and the transfer theorems.
`u`, `v` are the lifts of the columns `φ`, `t`, and `uSq`, `vSq` the lifts of their squares. The corrector of slot `i` uses `i + 1` and `i + 2`. -/
theorem remaining_rows {X H : Type*} [MeasurableSpace X] {μ : Measure X} [AddCommGroup H] [Module ℝ H] {E : LinearMap.BilinForm ℝ H}
    (hs : ∀ u v, E u v = E v u) (h0 : ∀ u, 0 ≤ E u u)
    {φ t : Fin 3 → X → ℝ} {u v uSq vSq : Fin 3 → H} {D Dt J Jt a : ℝ} {b bt : Fin 3 → ℝ}
    -- errors of the frame theorem, eigenvalue bound, frame cap
    (hL2 : ∀ i, l2 μ (fun p => φ i p - t i p) ≤ 25 / 1000000000)
    (hE : ∀ i, E (u i - v i) (u i - v i) ≤ (7 / 100000000 : ℝ) ^ 2)
    (hSup : ∀ i p, |φ i p - t i p| < 1 / 10000000)
    (hφ1 : ∀ i, l2 μ (φ i) = 1) (ht1 : ∀ i, l2 μ (t i) = 1)
    (hEig : ∀ i, E (u i) (u i) ≤ 3.838887282) (hF : ∀ p, ∑ i, φ i p ^ 2 < 1 / 2)
    -- square integrability
    (mφ : MemLp (fun p => ∑ i, φ i p ^ 2 - a) 2 μ) (mt : MemLp (fun p => ∑ i, t i p ^ 2 - a) 2 μ)
    (mφ2 : ∀ i, MemLp (fun p => φ i p ^ 2) 2 μ) (mt2 : ∀ i, MemLp (fun p => t i p ^ 2) 2 μ)
    -- the transfer theorems for these columns
    (tD : |D - Dt| ≤ (2 * cap / 3) * ∑ i, (√(E (u i) (u i)) + √(E (v i) (v i))) * √(E (u i - v i) (u i - v i)))
    (tJ : |J - Jt| ≤ (cap / 3) * ∑ i, (l2 μ (φ i) + l2 μ (t i)) * l2 μ (fun p => φ i p - t i p))
    (tSq : ∀ i B, (∀ᵐ p ∂μ, ‖φ i p + t i p‖ ≤ B) →
      l2 μ (fun p => φ i p ^ 2 - t i p ^ 2) ≤ B * l2 μ (fun p => φ i p - t i p))
    (tCor : ∀ B : Fin 3 → ℝ, (∀ j, ∀ᵐ p ∂μ, ‖φ j p + t j p‖ ≤ B j) → ∀ i,
      l2 μ (fun p => (φ (i + 1) p ^ 2 - φ (i + 2) p ^ 2) - (t (i + 1) p ^ 2 - t (i + 2) p ^ 2)) ≤
        B (i + 1) * l2 μ (fun p => φ (i + 1) p - t (i + 1) p) + B (i + 2) * l2 μ (fun p => φ (i + 2) p - t (i + 2) p))
    (tSqE : ∀ i (B ε : ℝ), 0 ≤ B → 0 ≤ ε → (∀ᵐ p ∂μ, |φ i p| ≤ B) → (∀ᵐ p ∂μ, |φ i p - t i p| ≤ ε) →
      √(E (uSq i - vSq i) (uSq i - vSq i)) ≤ 2 * B * √(E (u i - v i) (u i - v i)) + 2 * ε * √(E (v i) (v i)))
    (tQ : ∀ i (Eu Ev : ℝ), E (u i - v i) (u i - v i) ≤ Eu →
      E ((uSq (i + 1) - uSq (i + 2)) - (vSq (i + 1) - vSq (i + 2))) ((uSq (i + 1) - uSq (i + 2)) - (vSq (i + 1) - vSq (i + 2))) ≤ Ev →
      |b i - bt i| ≤ (2 * 0.378) * (√Eu * √(E (vSq (i + 1) - vSq (i + 2)) (vSq (i + 1) - vSq (i + 2))) + √(E (v i) (v i)) * √Ev + √Eu * √Ev))
    -- the rows of the trial
    (rD : Dt < 1.7789) (rJ : Jt < 0.2424) (rF : ∫ p, (∑ i, t i p ^ 2 - a) ^ 2 ∂μ < (0.1669 : ℝ) ^ 2)
    (rN : ∀ i, 0.3361 < ∫ p, (t (i + 1) p ^ 2 - t (i + 2) p ^ 2) ^ 2 ∂μ ∧ ∫ p, (t (i + 1) p ^ 2 - t (i + 2) p ^ 2) ^ 2 ∂μ < 0.3369)
    (rH : ∀ i, E (vSq (i + 1) - vSq (i + 2)) (vSq (i + 1) - vSq (i + 2)) < 2.7789) (rB : ∀ i, 1.8541 < bt i) :
    D < 1.779 ∧ J < 0.2425 ∧ l2 μ (fun p => ∑ i, φ i p ^ 2 - a) < 0.167 ∧
    (∀ i, 0.336 < ∫ p, (φ (i + 1) p ^ 2 - φ (i + 2) p ^ 2) ^ 2 ∂μ ∧ ∫ p, (φ (i + 1) p ^ 2 - φ (i + 2) p ^ 2) ^ 2 ∂μ < 0.337) ∧
    (∀ i, E (uSq (i + 1) - uSq (i + 2)) (uSq (i + 1) - uSq (i + 2)) < 2.779) ∧ ∀ i, 1.854 < b i := by
  have hcap (i p) := column_caps (φ := fun j => φ j p) (t := fun j => t j p) (hF p) (fun j => hSup j p) i
  have hv (i) : E (v i) (v i) ≤ 4 := trial_energy_le hs h0 (hEig i) (by
    have e : v i - u i = -(u i - v i) := by abel
    rw [e]
    simpa only [map_neg, LinearMap.neg_apply, neg_neg] using hE i)
  have hSq (i) := tSqE i 0.7072 (1 / 10000000) (by norm_num) (by norm_num) (.of_forall fun p => (hcap i p).1)
    (.of_forall fun p => (hSup i p).le)
  have hz (i : Fin 3) := corrector_energy_error hs h0 (hSq (i + 1)) (hSq (i + 2)) (hE _) (hE _) (hv _) (hv _)
  refine ⟨energy_row tD (fun i => (hEig i).trans (by norm_num)) hv hE rD, mass_row tJ hφ1 ht1 hL2 rJ,
    eigenNorm_row mφ mt (fun i => (mφ2 i).sub (mt2 i)) (fun i => tSq i 1.4143 (.of_forall fun p => (hcap i p).2)) hL2 rF,
    fun i => correctorMass_row ((mφ2 _).sub (mφ2 _)) ((mt2 _).sub (mt2 _))
      (tCor (fun _ => 1.4143) (fun j => .of_forall fun p => (hcap j p).2) i) (hL2 _) (hL2 _) (rN i),
    fun i => correctorEnergy_row hs h0 (hz i) (rH i), fun i => mixed_row (tQ i _ _ (hE i) ?_) (hv i) (rH i) (rB i)⟩
  rw [← Real.sq_sqrt (h0 _)]
  exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (hz i) 2

end Bolza.KYBall.FrameTransferClose

#print axioms Bolza.KYBall.FrameTransferClose.integral_of_scaled
#print axioms Bolza.KYBall.FrameTransferClose.integral_of_cycle
#print axioms Bolza.KYBall.FrameTransferClose.centered_square
#print axioms Bolza.KYBall.FrameTransferClose.eigenNorm_row
#print axioms Bolza.KYBall.FrameTransferClose.correctorMass_row
#print axioms Bolza.KYBall.FrameTransferClose.energy_row
#print axioms Bolza.KYBall.FrameTransferClose.mass_row
#print axioms Bolza.KYBall.FrameTransferClose.corrector_energy_error
#print axioms Bolza.KYBall.FrameTransferClose.correctorEnergy_row
#print axioms Bolza.KYBall.FrameTransferClose.mixed_row
#print axioms Bolza.KYBall.FrameTransferClose.trial_energy_le
#print axioms Bolza.KYBall.FrameTransferClose.column_caps
#print axioms Bolza.KYBall.FrameTransferClose.remaining_rows
