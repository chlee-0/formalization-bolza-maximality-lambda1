/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.QuarticBudgetMonotone

/-! The Schur mean correction `H_S` and row 18 of the uniform quartic budget (form level).

This follows the proof of the uniform quartic budget, the near-kernel remainder lemma and the
mass paragraph of the near-kernel region. There `𝒜(u,v) = E_ν(u,v) + c_s ∫ w u v`, `a₀ = D₀ + 2⟨·,·⟩`,
`ℬ = 𝒜 − a₀`, `h = 𝒜⁻¹ m`, `ψ = L₀⁻¹ m`, `w = 1 − m`, `0 ≤ m ≤ k² = S²t²`, `‖m‖₂ ≤ S t²`.
The mass minorant is `w(1 + 2h) dA`, and `G` is Schur-complemented against `1`. For a
mean-zero trial `f`, its mean against this density is `∫ f w(1+2h) = ∫ f (2wh − m)`. The proof
uses `‖wh − ψ‖₂ ≤ T_ψ/√(αβ) + S³t⁴/β` (row 17). The form bound
`|ℬ(u,v)| ≤ θ ‖u‖_{a₀} ‖v‖_{a₀}` and the lemma give `H_S` for mean subtraction, whose mass
denominator is at least `4π − t²`, proving row 18, with
`H_S = L + 2θS/√(2αβ) + 2S³t²/β` and `L = ℓ₀ + 2 d_ψ √(4π)`.

Setting: a real Hilbert space V whose inner product IS `a₀`; the L² space is a real inner
product space `H` with a continuous linear `ι : V → H` and `2‖ι v‖² ≤ ‖v‖²` (from `D₀ ≥ 0`).
Multiplication by m is an operator `Mm` on H with `‖Mm x‖ ≤ K ‖x‖` (`K = k²`); multiplication by
`w` is `x ↦ x − Mm x`. The form 𝒜 is a continuous bilinear form with `α ‖v‖² ≤ 𝒜(v,v)` and
`β ‖ι v‖² ≤ 𝒜(v,v)`. Here `h` and `ψ` are GIVEN weak solutions; existence is not used.

- `psi_norm_le`: `‖ψ‖_{a₀} ≤ ‖m‖/√2`.
- `h_mass_le`: `‖ι h‖ ≤ ‖m‖/β`.
- `diff_mass_le`: if `|ℬ(ψ,x)| ≤ T ‖x‖`, then `‖ι(h − ψ)‖ ≤ T/√(αβ)`.
- `wh_sub_psi`: `‖w·h − ψ‖ ≤ T/√(αβ) + K ‖m‖/β` (the row 17 bound, with `w h − ψ = (h − ψ) − m h`).
- `two_wh_sub_m`: `‖2 w·h − m‖ ≤ ‖2ψ − m‖ + 2 (T/√(αβ) + K ‖m‖/β)`.
- `HS_source`: with the source constants `I.alpha t`, `I.beta t`, `I.theta t`, `K = (S t)²`,
  `‖m‖ ≤ S t²`, `‖2ψ̃ − m‖ ≤ ℓ₀ t²`, `‖ι ψ − ψ̃‖ ≤ d_ψ t² √(4π)`: `‖2 w·h − m‖ ≤ t² H_S(t)`.
- `mean_eq`: for `⟪1, ι f⟫ = 0` and `Mm 1 = m`, the mean of f against `w·1 + 2 w·h` is
  `⟪2 w·h − m, ι f⟫`.
- `schur_le`: `λ ∑ᵢ ⟪ρ, ι fᵢ⟫² / D ≤ Λ_+ (∑ ‖ι fᵢ‖²) ‖2wh − m‖² / (4π − t²)`.
- `row18_source`: with `∑ ‖ι fᵢ‖² ≤ 3 + t² M_u`, `λ ≤ Λ_+` and `D ≥ 4π − t² > 0`, the Schur
  correction is at most `t⁴ q₁₈(t)`, the literal row 18 of `Inputs.q`.

Not here: the surface facts (that the actual 𝒜, a₀, m, w, h, ψ, ψ̃ and trials satisfy these
hypotheses: distortion and `c_s w ≥ β` coercivity, `|ψ − ψ̃| ≤ d_ψ t²` from
the residual barrier lemma, `h ≥ 0`, `∫ m = t²`, area 4π, `‖m‖_∞ ≤ k²`, mean-zero trials,
`∑ ‖fᵢ‖² ≤ 3 + t² M_u`), how the Schur term enters `N`, and all numerical values. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
namespace Bolza.FormSchurMean
open scoped InnerProductSpace

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- `‖ψ‖_{a₀} ≤ ‖m‖/√2` for the weak solution `ψ = L₀⁻¹ m`. -/
theorem psi_norm_le (ι : V →L[ℝ] H) (hι : ∀ v, 2 * ‖ι v‖ ^ 2 ≤ ‖v‖ ^ 2) (m : H) (ψ : V)
    (hψ : ∀ v, ⟪ψ, v⟫_ℝ = ⟪m, ι v⟫_ℝ) : ‖ψ‖ ≤ ‖m‖ / Real.sqrt 2 := by
  have h2 : (0 : ℝ) < Real.sqrt 2 := by positivity
  have hιψ : Real.sqrt 2 * ‖ι ψ‖ ≤ ‖ψ‖ := by
    have hsq : (Real.sqrt 2 * ‖ι ψ‖) ^ 2 ≤ ‖ψ‖ ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; exact hι ψ
    exact (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp hsq
  have hself : ‖ψ‖ ^ 2 ≤ ‖m‖ * ‖ι ψ‖ := by
    rw [← real_inner_self_eq_norm_sq, hψ]; exact real_inner_le_norm _ _
  rw [le_div_iff₀ h2]
  rcases (norm_nonneg ψ).eq_or_lt with h0 | hpos
  · rw [← h0, zero_mul]; exact norm_nonneg _
  · have hm : 0 ≤ ‖m‖ := norm_nonneg _
    have key : ‖ψ‖ ^ 2 * Real.sqrt 2 ≤ ‖m‖ * ‖ψ‖ := by
      calc ‖ψ‖ ^ 2 * Real.sqrt 2 ≤ ‖m‖ * ‖ι ψ‖ * Real.sqrt 2 :=
            mul_le_mul_of_nonneg_right hself h2.le
        _ = ‖m‖ * (Real.sqrt 2 * ‖ι ψ‖) := by ring
        _ ≤ ‖m‖ * ‖ψ‖ := mul_le_mul_of_nonneg_left hιψ hm
    nlinarith

/-- `β ‖ι h‖² ≤ 𝒜(h,h) = ⟨m, ι h⟩` gives `‖ι h‖ ≤ ‖m‖/β`. -/
theorem h_mass_le (ι : V →L[ℝ] H) (A : V →L[ℝ] V →L[ℝ] ℝ) (β : ℝ) (hβ0 : 0 < β)
    (hβ : ∀ v, β * ‖ι v‖ ^ 2 ≤ A v v) (m : H) (h : V) (hh : ∀ v, A h v = ⟪m, ι v⟫_ℝ) :
    ‖ι h‖ ≤ ‖m‖ / β := by
  have e1 : β * ‖ι h‖ ^ 2 ≤ ‖m‖ * ‖ι h‖ := by
    calc β * ‖ι h‖ ^ 2 ≤ A h h := hβ h
      _ = ⟪m, ι h⟫_ℝ := hh h
      _ ≤ ‖m‖ * ‖ι h‖ := real_inner_le_norm _ _
  rw [le_div_iff₀ hβ0]
  rcases (norm_nonneg (ι h)).eq_or_lt with h0 | hpos
  · rw [← h0]; simp
  · nlinarith

/-- `‖ι(h − ψ)‖ ≤ T/√(αβ)` when `|ℬ(ψ, x)| ≤ T ‖x‖`. -/
theorem diff_mass_le (ι : V →L[ℝ] H) (A : V →L[ℝ] V →L[ℝ] ℝ) (α β : ℝ) (hα0 : 0 < α)
    (hβ0 : 0 < β) (hα : ∀ v, α * ‖v‖ ^ 2 ≤ A v v) (hβ : ∀ v, β * ‖ι v‖ ^ 2 ≤ A v v)
    (m : H) (ψ h : V) (hψ : ∀ v, ⟪ψ, v⟫_ℝ = ⟪m, ι v⟫_ℝ) (hh : ∀ v, A h v = ⟪m, ι v⟫_ℝ)
    (T : ℝ) (hT0 : 0 ≤ T) (hT : ∀ x, |A ψ x - ⟪ψ, x⟫_ℝ| ≤ T * ‖x‖) :
    ‖ι (h - ψ)‖ ≤ T / Real.sqrt (α * β) := by
  set d := h - ψ with hd
  have hAd : A d d = -(A ψ d - ⟪ψ, d⟫_ℝ) := by
    have e1 : A d d = A h d - A ψ d := by rw [hd, map_sub A h ψ]; rfl
    rw [e1, hh, ← hψ]; ring
  have hB : A d d ≤ T * ‖d‖ := by
    rw [hAd]; exact (neg_le_abs _).trans (hT d)
  have hdα : ‖d‖ ≤ T / α := by
    rw [le_div_iff₀ hα0]
    have e : α * ‖d‖ ^ 2 ≤ T * ‖d‖ := (hα d).trans hB
    rcases (norm_nonneg d).eq_or_lt with h0 | hpos
    · rw [← h0]; simp [hT0]
    · nlinarith
  have hsq : β * ‖ι d‖ ^ 2 ≤ T * (T / α) :=
    (hβ d).trans (hB.trans (mul_le_mul_of_nonneg_left hdα hT0))
  have hab : 0 < α * β := mul_pos hα0 hβ0
  have hsq' : ‖ι d‖ ^ 2 ≤ (T / Real.sqrt (α * β)) ^ 2 := by
    rw [div_pow, Real.sq_sqrt hab.le, le_div_iff₀ hab]
    have e : T * (T / α) = T ^ 2 / α := by ring
    rw [e] at hsq
    have e2 : β * ‖ι d‖ ^ 2 * α ≤ T ^ 2 := by
      have := mul_le_mul_of_nonneg_right hsq hα0.le
      rwa [div_mul_cancel₀ _ hα0.ne'] at this
    nlinarith
  exact (sq_le_sq₀ (norm_nonneg _) (div_nonneg hT0 (Real.sqrt_nonneg _))).mp hsq'

/-- Row 17: `w h − ψ = (h − ψ) − m h`, so `‖w h − ψ‖ ≤ T/√(αβ) + K ‖m‖/β`. -/
theorem wh_sub_psi (ι : V →L[ℝ] H) (Mm : H →L[ℝ] H) (K : ℝ) (hK0 : 0 ≤ K)
    (hK : ∀ x, ‖Mm x‖ ≤ K * ‖x‖) (A : V →L[ℝ] V →L[ℝ] ℝ) (α β : ℝ) (hα0 : 0 < α)
    (hβ0 : 0 < β) (hα : ∀ v, α * ‖v‖ ^ 2 ≤ A v v) (hβ : ∀ v, β * ‖ι v‖ ^ 2 ≤ A v v)
    (m : H) (ψ h : V) (hψ : ∀ v, ⟪ψ, v⟫_ℝ = ⟪m, ι v⟫_ℝ) (hh : ∀ v, A h v = ⟪m, ι v⟫_ℝ)
    (T : ℝ) (hT0 : 0 ≤ T) (hT : ∀ x, |A ψ x - ⟪ψ, x⟫_ℝ| ≤ T * ‖x‖) :
    ‖(ι h - Mm (ι h)) - ι ψ‖ ≤ T / Real.sqrt (α * β) + K * ‖m‖ / β := by
  have e : (ι h - Mm (ι h)) - ι ψ = ι (h - ψ) - Mm (ι h) := by rw [map_sub]; abel
  have h1 := diff_mass_le ι A α β hα0 hβ0 hα hβ m ψ h hψ hh T hT0 hT
  have h2 : ‖Mm (ι h)‖ ≤ K * ‖m‖ / β := by
    calc ‖Mm (ι h)‖ ≤ K * ‖ι h‖ := hK _
      _ ≤ K * (‖m‖ / β) := mul_le_mul_of_nonneg_left (h_mass_le ι A β hβ0 hβ m h hh) hK0
      _ = K * ‖m‖ / β := by ring
  rw [e]
  exact (norm_sub_le _ _).trans (add_le_add h1 h2)

/-- `2 w h − m = (2ψ − m) + 2 (w h − ψ)`. -/
theorem two_wh_sub_m (ι : V →L[ℝ] H) (Mm : H →L[ℝ] H) (K : ℝ) (hK0 : 0 ≤ K)
    (hK : ∀ x, ‖Mm x‖ ≤ K * ‖x‖) (A : V →L[ℝ] V →L[ℝ] ℝ) (α β : ℝ) (hα0 : 0 < α)
    (hβ0 : 0 < β) (hα : ∀ v, α * ‖v‖ ^ 2 ≤ A v v) (hβ : ∀ v, β * ‖ι v‖ ^ 2 ≤ A v v)
    (m : H) (ψ h : V) (hψ : ∀ v, ⟪ψ, v⟫_ℝ = ⟪m, ι v⟫_ℝ) (hh : ∀ v, A h v = ⟪m, ι v⟫_ℝ)
    (T : ℝ) (hT0 : 0 ≤ T) (hT : ∀ x, |A ψ x - ⟪ψ, x⟫_ℝ| ≤ T * ‖x‖) :
    ‖(2 : ℝ) • (ι h - Mm (ι h)) - m‖ ≤
      ‖(2 : ℝ) • ι ψ - m‖ + 2 * (T / Real.sqrt (α * β) + K * ‖m‖ / β) := by
  have e : (2 : ℝ) • (ι h - Mm (ι h)) - m =
      ((2 : ℝ) • ι ψ - m) + (2 : ℝ) • ((ι h - Mm (ι h)) - ι ψ) := by
    rw [smul_sub (2 : ℝ) (ι h - Mm (ι h)) (ι ψ)]; abel
  have h1 := wh_sub_psi ι Mm K hK0 hK A α β hα0 hβ0 hα hβ m ψ h hψ hh T hT0 hT
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
  rw [norm_smul, Real.norm_two]
  exact mul_le_mul_of_nonneg_left h1 (by norm_num)

/-- `H_S` in source form: `‖2 w h − m‖ ≤ t² H_S(t)`. -/
theorem HS_source (I : QuarticBudgetMonotone.Inputs) (t : ℝ) (ht : 0 < t) (hk1 : I.k t < 1)
    (hS : 0 < I.S) (hell : 0 ≤ I.ell0) (hdpsi : 0 ≤ I.dpsi)
    (ι : V →L[ℝ] H) (hι : ∀ v, 2 * ‖ι v‖ ^ 2 ≤ ‖v‖ ^ 2) (Mm : H →L[ℝ] H)
    (hK : ∀ x, ‖Mm x‖ ≤ I.k t ^ 2 * ‖x‖) (A : V →L[ℝ] V →L[ℝ] ℝ)
    (hα : ∀ v, I.alpha t * ‖v‖ ^ 2 ≤ A v v) (hβ : ∀ v, I.beta t * ‖ι v‖ ^ 2 ≤ A v v)
    (hθ : ∀ u v, |A u v - ⟪u, v⟫_ℝ| ≤ I.theta t * ‖u‖ * ‖v‖)
    (m : H) (hm : ‖m‖ ≤ I.S * t ^ 2) (ψ h : V) (hψ : ∀ v, ⟪ψ, v⟫_ℝ = ⟪m, ι v⟫_ℝ)
    (hh : ∀ v, A h v = ⟪m, ι v⟫_ℝ) (ψt : H) (hψt : ‖(2 : ℝ) • ψt - m‖ ≤ I.ell0 * t ^ 2)
    (hres : ‖ι ψ - ψt‖ ≤ I.dpsi * t ^ 2 * Real.sqrt (4 * Real.pi)) :
    ‖(2 : ℝ) • (ι h - Mm (ι h)) - m‖ ≤ t ^ 2 * I.HS t := by
  have hk0 : 0 < I.k t := mul_pos hS ht
  have hs0 : 0 < I.k t ^ 2 := by positivity
  have hs1 : I.k t ^ 2 < 1 := by nlinarith
  have hα0 : 0 < I.alpha t := by
    unfold QuarticBudgetMonotone.Inputs.alpha; exact div_pos (by linarith) (by linarith)
  have hβ0 : 0 < I.beta t := QuarticBudgetMonotone.betaS_pos hs0 hs1
  have hak : 0 ≤ I.ak t := by
    unfold QuarticBudgetMonotone.Inputs.ak; exact div_nonneg (by linarith) (by linarith)
  have hθ0 : 0 ≤ I.theta t := hak.trans (le_max_left _ _)
  have hm0 : 0 ≤ ‖m‖ := norm_nonneg _
  set T := I.theta t * (‖m‖ / Real.sqrt 2) with hTdef
  have hT0 : 0 ≤ T := mul_nonneg hθ0 (by positivity)
  have hψn := psi_norm_le ι hι m ψ hψ
  have hT : ∀ x, |A ψ x - ⟪ψ, x⟫_ℝ| ≤ T * ‖x‖ := by
    intro x
    calc |A ψ x - ⟪ψ, x⟫_ℝ| ≤ I.theta t * ‖ψ‖ * ‖x‖ := hθ ψ x
      _ ≤ T * ‖x‖ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hψn hθ0) (norm_nonneg _)
  have hmain := two_wh_sub_m ι Mm (I.k t ^ 2) hs0.le hK A (I.alpha t) (I.beta t) hα0 hβ0
    hα hβ m ψ h hψ hh T hT0 hT
  -- `‖2ψ − m‖ ≤ L t²`
  have hL : ‖(2 : ℝ) • ι ψ - m‖ ≤ I.Lres * t ^ 2 := by
    have e : (2 : ℝ) • ι ψ - m = ((2 : ℝ) • ψt - m) + (2 : ℝ) • (ι ψ - ψt) := by
      rw [smul_sub]; abel
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_two]
    unfold QuarticBudgetMonotone.Inputs.Lres
    nlinarith
  -- the two remaining terms
  have hsq2 : Real.sqrt 2 * Real.sqrt (I.alpha t * I.beta t) =
      Real.sqrt (2 * I.alpha t * I.beta t) := by
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), mul_assoc]
  have hab : 0 < Real.sqrt (2 * I.alpha t * I.beta t) := by positivity
  have h2pos : 0 < Real.sqrt 2 := by positivity
  have habpos : 0 < Real.sqrt (I.alpha t * I.beta t) := Real.sqrt_pos.mpr (mul_pos hα0 hβ0)
  have hTterm : T / Real.sqrt (I.alpha t * I.beta t) ≤
      I.theta t * I.S * t ^ 2 / Real.sqrt (2 * I.alpha t * I.beta t) := by
    rw [hTdef, ← hsq2]
    have : I.theta t * (‖m‖ / Real.sqrt 2) / Real.sqrt (I.alpha t * I.beta t) =
        I.theta t * ‖m‖ / (Real.sqrt 2 * Real.sqrt (I.alpha t * I.beta t)) := by
      field_simp
    rw [this]
    apply div_le_div_of_nonneg_right _ (by positivity)
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hm hθ0
  have hKterm : I.k t ^ 2 * ‖m‖ / I.beta t ≤ I.S ^ 3 * t ^ 4 / I.beta t := by
    apply div_le_div_of_nonneg_right _ hβ0.le
    unfold QuarticBudgetMonotone.Inputs.k
    have : (I.S * t) ^ 2 * (I.S * t ^ 2) = I.S ^ 3 * t ^ 4 := by ring
    rw [← this]; exact mul_le_mul_of_nonneg_left hm (by positivity)
  have hfinal : I.Lres * t ^ 2 + 2 * (I.theta t * I.S * t ^ 2 /
      Real.sqrt (2 * I.alpha t * I.beta t) + I.S ^ 3 * t ^ 4 / I.beta t) = t ^ 2 * I.HS t := by
    unfold QuarticBudgetMonotone.Inputs.HS
    field_simp
    ring
  rw [← hfinal]
  linarith

/-- The mean of a mean-zero trial against the density `w·1 + 2 w·h`. -/
theorem mean_eq (ι : V →L[ℝ] H) (Mm : H →L[ℝ] H) (one m : H) (hone : Mm one = m) (h f : V)
    (hf : ⟪one, ι f⟫_ℝ = 0) :
    ⟪(one - Mm one) + (2 : ℝ) • (ι h - Mm (ι h)), ι f⟫_ℝ =
      ⟪(2 : ℝ) • (ι h - Mm (ι h)) - m, ι f⟫_ℝ := by
  rw [hone, inner_add_left, inner_sub_left, inner_sub_left, hf]; ring

/-- Cauchy–Schwarz for the Schur correction. -/
theorem schur_le {n : Type*} [Fintype n] (g : H) (x : n → H) (lam Lam Dρ D : ℝ)
    (hlam0 : 0 ≤ lam) (hlam : lam ≤ Lam) (hD : 0 < D) (hDρ : D ≤ Dρ) :
    lam * (∑ i, ⟪g, x i⟫_ℝ ^ 2) / Dρ ≤ Lam * (∑ i, ‖x i‖ ^ 2) * ‖g‖ ^ 2 / D := by
  have hcs : ∑ i, ⟪g, x i⟫_ℝ ^ 2 ≤ (∑ i, ‖x i‖ ^ 2) * ‖g‖ ^ 2 := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    have h1 : |⟪g, x i⟫_ℝ| ≤ ‖g‖ * ‖x i‖ := abs_real_inner_le_norm _ _
    have h2 : ⟪g, x i⟫_ℝ ^ 2 ≤ (‖g‖ * ‖x i‖) ^ 2 :=
      sq_le_sq' (by linarith [neg_abs_le ⟪g, x i⟫_ℝ]) ((le_abs_self _).trans h1)
    nlinarith
  have hS0 : 0 ≤ ∑ i, ⟪g, x i⟫_ℝ ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hDρ0 : 0 < Dρ := hD.trans_le hDρ
  calc lam * (∑ i, ⟪g, x i⟫_ℝ ^ 2) / Dρ ≤ lam * (∑ i, ⟪g, x i⟫_ℝ ^ 2) / D :=
        div_le_div_of_nonneg_left (mul_nonneg hlam0 hS0) hD hDρ
    _ ≤ Lam * ((∑ i, ‖x i‖ ^ 2) * ‖g‖ ^ 2) / D := by
        apply div_le_div_of_nonneg_right _ hD.le
        exact mul_le_mul hlam hcs hS0 (hlam0.trans hlam)
    _ = Lam * (∑ i, ‖x i‖ ^ 2) * ‖g‖ ^ 2 / D := by ring

/-- Row 18: the Schur mean correction is at most `t⁴ q₁₈(t)`. -/
theorem row18_source (I : QuarticBudgetMonotone.Inputs) (t : ℝ) (ht : 0 < t) (hk1 : I.k t < 1)
    (hS : 0 < I.S) (hell : 0 ≤ I.ell0) (hdpsi : 0 ≤ I.dpsi) (hπ : t ^ 2 < 4 * Real.pi)
    (ι : V →L[ℝ] H) (hι : ∀ v, 2 * ‖ι v‖ ^ 2 ≤ ‖v‖ ^ 2) (Mm : H →L[ℝ] H)
    (hK : ∀ x, ‖Mm x‖ ≤ I.k t ^ 2 * ‖x‖) (A : V →L[ℝ] V →L[ℝ] ℝ)
    (hα : ∀ v, I.alpha t * ‖v‖ ^ 2 ≤ A v v) (hβ : ∀ v, I.beta t * ‖ι v‖ ^ 2 ≤ A v v)
    (hθ : ∀ u v, |A u v - ⟪u, v⟫_ℝ| ≤ I.theta t * ‖u‖ * ‖v‖)
    (one m : H) (hone : Mm one = m) (hm : ‖m‖ ≤ I.S * t ^ 2) (ψ h : V)
    (hψ : ∀ v, ⟪ψ, v⟫_ℝ = ⟪m, ι v⟫_ℝ) (hh : ∀ v, A h v = ⟪m, ι v⟫_ℝ) (ψt : H)
    (hψt : ‖(2 : ℝ) • ψt - m‖ ≤ I.ell0 * t ^ 2)
    (hres : ‖ι ψ - ψt‖ ≤ I.dpsi * t ^ 2 * Real.sqrt (4 * Real.pi))
    {n : Type*} [Fintype n] (f : n → V) (hf : ∀ i, ⟪one, ι (f i)⟫_ℝ = 0)
    (hmass : ∑ i, ‖ι (f i)‖ ^ 2 ≤ 3 + t ^ 2 * I.Mu) (lam : ℝ) (hlam0 : 0 ≤ lam)
    (hlam : lam ≤ I.Lam) (Dρ : ℝ) (hDρ : 4 * Real.pi - t ^ 2 ≤ Dρ) :
    lam * (∑ i, ⟪(one - Mm one) + (2 : ℝ) • (ι h - Mm (ι h)), ι (f i)⟫_ℝ ^ 2) / Dρ ≤
      t ^ 4 * QuarticBudgetMonotone.Inputs.q I 17 t := by
  have hD : 0 < 4 * Real.pi - t ^ 2 := by linarith
  set g := (2 : ℝ) • (ι h - Mm (ι h)) - m with hg
  have hmean : ∀ i, ⟪(one - Mm one) + (2 : ℝ) • (ι h - Mm (ι h)), ι (f i)⟫_ℝ =
      ⟪g, ι (f i)⟫_ℝ := fun i => mean_eq ι Mm one m hone h (f i) (hf i)
  simp_rw [hmean]
  have h1 := schur_le g (fun i => ι (f i)) lam I.Lam Dρ (4 * Real.pi - t ^ 2) hlam0 hlam hD hDρ
  have hgn : ‖g‖ ≤ t ^ 2 * I.HS t :=
    HS_source I t ht hk1 hS hell hdpsi ι hι Mm hK A hα hβ hθ m hm ψ h hψ hh ψt hψt hres
  have hLam : 0 ≤ I.Lam := hlam0.trans hlam
  have hsum0 : 0 ≤ ∑ i, ‖ι (f i)‖ ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hg2 : ‖g‖ ^ 2 ≤ (t ^ 2 * I.HS t) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hgn 2
  have h2 : I.Lam * (∑ i, ‖ι (f i)‖ ^ 2) * ‖g‖ ^ 2 / (4 * Real.pi - t ^ 2) ≤
      I.Lam * (3 + t ^ 2 * I.Mu) * (t ^ 2 * I.HS t) ^ 2 / (4 * Real.pi - t ^ 2) := by
    apply div_le_div_of_nonneg_right _ hD.le
    apply mul_le_mul (mul_le_mul_of_nonneg_left hmass hLam) hg2 (sq_nonneg _)
    exact mul_nonneg hLam (hsum0.trans hmass)
  have hq : QuarticBudgetMonotone.Inputs.q I 17 t =
      I.Lam * (3 + t ^ 2 * I.Mu) * I.HS t ^ 2 / (4 * Real.pi - t ^ 2) := rfl
  rw [hq]
  calc _ ≤ _ := h1
    _ ≤ _ := h2
    _ = t ^ 4 * (I.Lam * (3 + t ^ 2 * I.Mu) * I.HS t ^ 2 / (4 * Real.pi - t ^ 2)) := by
        rw [mul_div_assoc', mul_pow]; ring

end Bolza.FormSchurMean

run_cmd do
  for n in [``Bolza.FormSchurMean.psi_norm_le, ``Bolza.FormSchurMean.h_mass_le,
      ``Bolza.FormSchurMean.diff_mass_le, ``Bolza.FormSchurMean.wh_sub_psi,
      ``Bolza.FormSchurMean.two_wh_sub_m, ``Bolza.FormSchurMean.HS_source,
      ``Bolza.FormSchurMean.mean_eq, ``Bolza.FormSchurMean.schur_le,
      ``Bolza.FormSchurMean.row18_source] do
    let info ← Lean.getConstInfo n
    if info.type.hasSorry then Lean.throwError m!"{n}: recovery in TYPE"
    if let some value := info.value? then
      if value.hasSorry then Lean.throwError m!"{n}: recovery in VALUE"

#print axioms Bolza.FormSchurMean.psi_norm_le
#print axioms Bolza.FormSchurMean.h_mass_le
#print axioms Bolza.FormSchurMean.diff_mass_le
#print axioms Bolza.FormSchurMean.wh_sub_psi
#print axioms Bolza.FormSchurMean.two_wh_sub_m
#print axioms Bolza.FormSchurMean.HS_source
#print axioms Bolza.FormSchurMean.mean_eq
#print axioms Bolza.FormSchurMean.schur_le
#print axioms Bolza.FormSchurMean.row18_source
