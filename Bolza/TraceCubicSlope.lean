/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.TraceCubicSlot

/-! The cubic slope `b₃|ŷ|` of the Region II trace bound (algebraic level).

Region II argument: the six frozen cubic terms integrate to the two-invariant
polynomial `A y₁y₂y₃ + B ∑_cyc y₁x₂x₃`; the stored totals give `A_n < 0 < B_n` and
`|A_n| < 3B_n`; AM–GM gives `|y₁y₂y₃| ≤ |y|³/(3√3)`, Cauchy–Schwarz gives
`|∑_cyc y₁x₂x₃| ≤ |y||x|²/√3`, so on the unit direction the cubic is at most `b₃|ŷ|` with
`b₃ = B_n/√(3(2W)³)`; squaring gives the rational comparison `b₃ ≤ 23327279/50000000 < 0.4666`.

* `twoInv A B x y = A y₀y₁y₂ + B (y₀x₁x₂ + x₀y₁x₂ + x₀x₁y₂)`; `twoInv_of_form`: an invariant
  cubic of `TraceCubicSlot.cubic_form` whose three mixed coefficients are equal is `twoInv`.
* `amgm3`, `pure_bound` (`27(y₀y₁y₂)² ≤ |y|⁶`), `mixed_bound` (`3(∑_cyc)² ≤ |y|²|x|⁴`).
* `two_invariant_slope`: `0 ≤ B`, `|A| ≤ 3B`, `B² ≤ 3b₃²`, `0 ≤ b₃`, `|x|² + |y|² = 1`,
  `Y ≥ 0`, `Y² = |y|²` ⟹ `|twoInv A B x y| ≤ b₃ Y`. The square comparison is the source's form.
* `twoInv_smul` (`z = t ẑ` gives `t³`), `cubic_slot`: a quantity equal to `t³·twoInv` is at most
  `t³ b₃ Y` for `t ≥ 0`.
* `trace_order_slope`: `TraceCubicSlot.trace_order_cubic` with the trial cubic `∑Q₃(φ̂ᵢ)`, the
  corrector term `∑Q₁(uᵢ)` and `2λQ₁(ψ̃,χ̃)` replaced by `t³ b₃ Y`, under the premise that their sum
  is `t³·twoInv A B x̂ ŷ` on the unit direction.

Not here: that premise itself (the identification of the three actual terms with one integrated
two-invariant polynomial: B.5 covariance, normalizations `μ`, `W`, the factor-two lift), the
values `A_n`, `B_n` and their comparisons, the trial-to-
true difference `∑[Q₃(φᵢ) − Q₃(φ̂ᵢ)]` (part of `ε₃′`), and all other premises of the consumers. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
namespace Bolza.TraceCubicSlope
open TraceQuadSlot MeasureTheory QuarticBudgetMonotone TraceCubicSlot

/-- The two-invariant cubic of the source, in raw kernel coordinates `(x, y)`. -/
def twoInv (A B : ℝ) (x y : Fin 3 → ℝ) : ℝ :=
  A * (y 0 * y 1 * y 2) + B * (y 0 * x 1 * x 2 + x 0 * y 1 * x 2 + x 0 * x 1 * y 2)

/-- An invariant cubic with equal mixed coefficients is the two-invariant cubic. -/
theorem twoInv_of_form {τ : K → K → K → ℝ} (hτ : IsTri τ)
    (h1 : ∀ v, τ (sflip s01 v) (sflip s01 v) (sflip s01 v) = τ v v v)
    (h2 : ∀ v, τ (sflip s02 v) (sflip s02 v) (sflip s02 v) = τ v v v)
    (h3 : ∀ v, τ (anti v) (anti v) (anti v) = τ v v v) (Bc : ℝ)
    (hB0 : cub τ (e 1 + e 2, e 0) = Bc) (hB1 : cub τ (e 0 + e 2, e 1) = Bc)
    (hB2 : cub τ (e 0 + e 1, e 2) = Bc) (x y : Fin 3 → ℝ) :
    cub τ (x, y) = twoInv (cub τ (0, fun _ => 1)) Bc x y := by
  rw [cubic_form hτ h1 h2 h3 (x, y), hB0, hB1, hB2]
  simp only [twoInv]
  ring

/-- Three-term AM–GM. -/
theorem amgm3 (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    27 * (a * b * c) ≤ (a + b + c) ^ 3 := by
  nlinarith [mul_nonneg (add_nonneg (add_nonneg ha hb) hc)
      (add_nonneg (add_nonneg (sq_nonneg (a - b)) (sq_nonneg (b - c))) (sq_nonneg (c - a))),
    mul_nonneg ha (sq_nonneg (b - c)), mul_nonneg hb (sq_nonneg (c - a)),
    mul_nonneg hc (sq_nonneg (a - b))]

/-- The pure monomial: `27 (y₀y₁y₂)² ≤ |y|⁶`. -/
theorem pure_bound (y : Fin 3 → ℝ) :
    27 * (y 0 * y 1 * y 2) ^ 2 ≤ (y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2) ^ 3 := by
  have h := amgm3 (y 0 ^ 2) (y 1 ^ 2) (y 2 ^ 2) (sq_nonneg _) (sq_nonneg _) (sq_nonneg _)
  calc 27 * (y 0 * y 1 * y 2) ^ 2 = 27 * (y 0 ^ 2 * y 1 ^ 2 * y 2 ^ 2) := by ring
    _ ≤ _ := h

/-- The cyclic mixed sum: `3 (∑_cyc y₀x₁x₂)² ≤ |y|² |x|⁴`. -/
theorem mixed_bound (x y : Fin 3 → ℝ) :
    3 * (y 0 * x 1 * x 2 + x 0 * y 1 * x 2 + x 0 * x 1 * y 2) ^ 2 ≤
      (y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2) * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) ^ 2 := by
  have hcs : (y 0 * x 1 * x 2 + x 0 * y 1 * x 2 + x 0 * x 1 * y 2) ^ 2 ≤
      (y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2) *
        ((x 1 * x 2) ^ 2 + (x 0 * x 2) ^ 2 + (x 0 * x 1) ^ 2) := by
    nlinarith [sq_nonneg (y 0 * (x 0 * x 2) - y 1 * (x 1 * x 2)),
      sq_nonneg (y 0 * (x 0 * x 1) - y 2 * (x 1 * x 2)),
      sq_nonneg (y 1 * (x 0 * x 1) - y 2 * (x 0 * x 2))]
  have hq : 3 * ((x 1 * x 2) ^ 2 + (x 0 * x 2) ^ 2 + (x 0 * x 1) ^ 2) ≤
      (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) ^ 2 := by
    nlinarith [sq_nonneg (x 0 ^ 2 - x 1 ^ 2), sq_nonneg (x 0 ^ 2 - x 2 ^ 2),
      sq_nonneg (x 1 ^ 2 - x 2 ^ 2)]
  have hy : 0 ≤ y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hq hy]

/-- The cubic slope on the unit direction: `|A y₀y₁y₂ + B ∑_cyc y₀x₁x₂| ≤ b₃ Y`. -/
theorem two_invariant_slope (A B b3 Y : ℝ) (x y : Fin 3 → ℝ)
    (hB : 0 ≤ B) (hA : |A| ≤ 3 * B) (hb3 : 0 ≤ b3) (hBb : B ^ 2 ≤ 3 * b3 ^ 2)
    (hY : 0 ≤ Y) (hYy : Y ^ 2 = y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2)
    (hunit : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + (y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2) = 1) :
    |twoInv A B x y| ≤ b3 * Y := by
  have hPb := pure_bound y
  have hQb := mixed_bound x y
  unfold twoInv
  set P := y 0 * y 1 * y 2
  set Q := y 0 * x 1 * x 2 + x 0 * y 1 * x 2 + x 0 * x 1 * y 2
  set r2 := x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2
  have hr : r2 = 1 - Y ^ 2 := by rw [hYy]; linarith
  have hr0 : 0 ≤ r2 := by positivity
  have hP : 27 * P ^ 2 ≤ (Y ^ 3) ^ 2 := by
    calc 27 * P ^ 2 ≤ (y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2) ^ 3 := hPb
      _ = (Y ^ 3) ^ 2 := by rw [← hYy]; ring
  have hQ : 3 * Q ^ 2 ≤ (Y * r2) ^ 2 := by
    calc 3 * Q ^ 2 ≤ (y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2) * r2 ^ 2 := hQb
      _ = (Y * r2) ^ 2 := by rw [← hYy]; ring
  set s := Real.sqrt 3
  have hs0 : 0 ≤ s := Real.sqrt_nonneg 3
  have hs2 : s ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hY3 : 0 ≤ Y ^ 3 := pow_nonneg hY 3
  have hYr : 0 ≤ Y * r2 := mul_nonneg hY hr0
  have hP' : s * 3 * |P| ≤ Y ^ 3 := by
    have h1 : (s * 3 * |P|) ^ 2 ≤ (Y ^ 3) ^ 2 := by
      calc (s * 3 * |P|) ^ 2 = s ^ 2 * 9 * |P| ^ 2 := by ring
        _ = 27 * P ^ 2 := by rw [hs2, sq_abs]; ring
        _ ≤ _ := hP
    have h0 : 0 ≤ s * 3 * |P| := by positivity
    nlinarith
  have hQ' : s * |Q| ≤ Y * r2 := by
    have h1 : (s * |Q|) ^ 2 ≤ (Y * r2) ^ 2 := by
      calc (s * |Q|) ^ 2 = s ^ 2 * |Q| ^ 2 := by ring
        _ = 3 * Q ^ 2 := by rw [hs2, sq_abs]
        _ ≤ _ := hQ
    have h0 : 0 ≤ s * |Q| := by positivity
    nlinarith
  have hBs : B ≤ s * b3 := by
    have h1 : B ^ 2 ≤ (s * b3) ^ 2 := by rw [mul_pow, hs2]; exact hBb
    have h0 : 0 ≤ s * b3 := mul_nonneg hs0 hb3
    nlinarith
  have hPQ : 0 ≤ 3 * |P| + |Q| := by positivity
  calc |A * P + B * Q| ≤ |A * P| + |B * Q| := abs_add_le _ _
    _ = |A| * |P| + B * |Q| := by rw [abs_mul A P, abs_mul B Q, abs_of_nonneg hB]
    _ ≤ 3 * B * |P| + B * |Q| := by
        have := mul_le_mul_of_nonneg_right hA (abs_nonneg P)
        linarith
    _ = B * (3 * |P| + |Q|) := by ring
    _ ≤ (s * b3) * (3 * |P| + |Q|) := mul_le_mul_of_nonneg_right hBs hPQ
    _ = b3 * (s * 3 * |P| + s * |Q|) := by ring
    _ ≤ b3 * (Y ^ 3 + Y * r2) := mul_le_mul_of_nonneg_left (add_le_add hP' hQ') hb3
    _ = b3 * Y := by rw [hr]; ring

/-- Scaling `z = t ẑ`: the cubic is homogeneous of degree three. -/
theorem twoInv_smul (A B t : ℝ) (x y : Fin 3 → ℝ) :
    twoInv A B (fun i => t * x i) (fun i => t * y i) = t ^ 3 * twoInv A B x y := by
  simp only [twoInv]
  ring

/-- A cubic slot `t³·twoInv` on the unit direction is at most `t³ b₃ Y`. -/
theorem cubic_slot (A B b3 Y t : ℝ) (x y : Fin 3 → ℝ) (ht : 0 ≤ t)
    (hB : 0 ≤ B) (hA : |A| ≤ 3 * B) (hb3 : 0 ≤ b3) (hBb : B ^ 2 ≤ 3 * b3 ^ 2)
    (hY : 0 ≤ Y) (hYy : Y ^ 2 = y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2)
    (hunit : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + (y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2) = 1) :
    t ^ 3 * twoInv A B x y ≤ t ^ 3 * (b3 * Y) := by
  have h := two_invariant_slope A B b3 Y x y hB hA hb3 hBb hY hYy hunit
  exact mul_le_mul_of_nonneg_left (le_trans (le_abs_self _) h) (pow_nonneg ht 3)

/-- `trace_order_cubic` with the remaining cubic terms (trial cubic `∑Q₃(φ̂ᵢ)`, `∑Q₁(uᵢ)` and
`2λQ₁(ψ̃,χ̃)`) replaced by the slope `t³ b₃ Y`, when their sum is `t³·twoInv A B x̂ ŷ`. -/
theorem trace_order_slope {V : Type*} [AddCommGroup V] [Module ℝ V]
    {Ev : Type*} [AddCommGroup Ev] [Module ℝ Ev]
    {Ef : Type*} [AddCommGroup Ef] [Module ℝ Ef] (B : Ev →ₗ[ℝ] Ev →ₗ[ℝ] ℝ)
    {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (D0 P M Mm Mψ Mg Mmψ : LinearMap.BilinForm ℝ V)
    (I : Inputs) (t lam : ℝ) (ht : 0 < t) (hS : 0 < I.S) (hk1 : I.S * t < 1)
    (hlam0 : 0 ≤ lam) (hlam : lam ≤ I.Lam) (hMu : 0 ≤ I.Mu)
    (Q1 : Ev →ₗ[ℝ] Ev →ₗ[ℝ] ℝ) (Qh : Ev → Ev → ℝ)
    (hQ1 : ∀ f g, |Q1 f g| ≤ 2 * (I.S * t) * (Real.sqrt (B f f) * Real.sqrt (B g g)))
    (hQh : ∀ f g, |Qh f g| ≤
      2 * (I.S * t) ^ 2 / (1 - I.S * t) * (Real.sqrt (B f f) * Real.sqrt (B g g)))
    (psi chi chiW : Ev) (hpsi : Real.sqrt (B psi psi) ≤ I.gpsi * t ^ 2)
    (hd : Real.sqrt (B (chi - chiW) (chi - chiW)) ≤ t * I.dW t / Real.sqrt 8)
    (hchi : Real.sqrt (B chi chi) ≤ I.gchi t)
    (m psiF chiF : X → ℝ) (hm : ∀ᵐ x ∂μ, 0 ≤ m x)
    (hpsiF : ∀ᵐ x ∂μ, 0 ≤ psiF x ∧ psiF x ≤ I.S ^ 2 * t ^ 2 / 2)
    (hchiF : ∀ᵐ x ∂μ, 0 ≤ chiF x) (hchii : Integrable chiF μ)
    (hmass : ∫ x, chiF x ∂μ ≤ (3 + t ^ 2 * I.Mu) / 2)
    (φ φh u : Fin 3 → V) (one : V) (hD0 : ∀ x y, D0 x y = D0 y x) (hM : ∀ x y, M x y = M y x)
    (hMg : ∀ x y, Mg x y = Mg y x) (heig : ∀ i v, D0 (φ i) v = lam * M (φ i) v)
    (hnorm : ∀ i, M (φ i) (φ i) = 1) (horth : ∀ i, M (φ i) (u i) = 0)
    (Jψ Bψχ E : ℝ) (hNK : ∑ i, (Mψ + Mg) (φh i + u i) (φh i + u i) = Jψ - Bψχ + E)
    (hJ : Jψ = ∑ i, (Mψ (φh i + u i) (φh i + u i) - Mmψ (φh i + u i) (φh i + u i)))
    (hB : Bψχ = Q1 psi chi + Qh psi chi +
      ∫ x, (I.csT t * (1 - m x) - 2) * psiF x * chiF x ∂μ)
    (hdpsi : 0 ≤ I.dpsi) (hrchi : 0 ≤ I.rchi)
    (R : Ef →ₗ[ℝ] Ev) (L2 : Ef → ℝ) (hR : ∀ v, Real.sqrt (B (R v) (R v)) ≤ L2 v / Real.sqrt 8)
    (mE WhatE Lψ Lχ : Ef) (ψt χt : Ev)
    (hψ : psi = R mE) (hχW : chiW = R WhatE) (hψt : R Lψ = ψt) (hχt : R Lχ = χt)
    (hg0 : Real.sqrt (B χt χt) ≤ I.g0)
    (hrW : L2 (WhatE - Lχ) ≤ I.rchi * Real.sqrt (4 * Real.pi))
    (hrψ : L2 (mE - Lψ) ≤ 2 * I.dpsi * t ^ 2 * Real.sqrt (4 * Real.pi))
    (h16 : -(2 * lam * E) ≤ t ^ 4 * Inputs.q I 15 t)
    (he2 : -(2 * lam * ∑ i, Mg (φ i - φh i) (φ i - φh i)) ≤ t ^ 2 * I.eps2 t)
    (he3 : -(4 * lam * ∑ i, Mg (φ i - φh i) (φh i)) ≤
      t ^ 3 * (4 * I.Lam * I.etap * Real.sqrt (3 * I.Pphi) * (I.p t / Real.sqrt (I.alpha t * I.beta t) + I.S ^ 3 * t / 2)))
    (h17 : -(4 * lam * ∑ i, Mg (φ i - φh i) (u i)) ≤ t ^ 4 * Inputs.q I 16 t)
    (h18 : lam * ∑ i, (M one (φ i + u i) - Mm one (φ i + u i) + 2 * (Mψ + Mg) one (φ i + u i)) ^ 2 /
        (M one one - Mm one one + 2 * (Mψ + Mg) one one) ≤ t ^ 4 * Inputs.q I 17 t)
    (Qa Qb Qc Rl Rr : LinearMap.BilinForm ℝ V) (hP : P = Qa + Qb + Qc + Rl + Rr)
    (ha : ∀ x y, Qa x y = Qa y x) (hb : ∀ x y, Qb x y = Qb y x)
    (hc : ∀ x y, Qc x y = Qc y x) (hl : ∀ x y, Rl x y = Rl y x)
    (hmS : ∀ x y, Mm x y = Mm y x) (hψS : ∀ x y, Mψ x y = Mψ y x)
    (hmψS : ∀ x y, Mmψ x y = Mmψ y x)
    (B2 : ℝ) (hsecond : (∑ i, (Qb (φ i) (φ i) + 2 * Qa (φ i) (u i))) +
        lam * (∑ i, (Mm (φ i) (φ i) - 2 * Mψ (φ i) (φ i))) +
        (∑ i, (D0 (u i) (u i) - lam * M (u i) (u i))) ≤ B2)
    (β : ℝ) (ys : Octahedral.Triple)
    (hQa : ∀ i j, Qa (φ i) (φ j) = Octahedral.splitting β ys i j)
    (hcross : ∑ i, (Mm - 2 • Mψ) (φ i) (u i) = 0)
    (hq2 : ∑ i, Qb (φ i) (u i) = 0)
    (A Bc b3 Y : ℝ) (xh yh : Fin 3 → ℝ) (hBc : 0 ≤ Bc) (hA : |A| ≤ 3 * Bc) (hb3 : 0 ≤ b3)
    (hBb : Bc ^ 2 ≤ 3 * b3 ^ 2) (hY : 0 ≤ Y) (hYy : Y ^ 2 = yh 0 ^ 2 + yh 1 ^ 2 + yh 2 ^ 2)
    (hunit : xh 0 ^ 2 + xh 1 ^ 2 + xh 2 ^ 2 + (yh 0 ^ 2 + yh 1 ^ 2 + yh 2 ^ 2) = 1)
    (hcub : (∑ i, Qc (φh i) (φh i)) + (∑ i, Qa (u i) (u i)) + 2 * lam * Q1 ψt χt =
      t ^ 3 * twoInv A Bc xh yh) :
    (∑ i, (D0 (φ i + u i) (φ i + u i) + P (φ i + u i) (φ i + u i))) -
        lam * ((∑ i, (M (φ i + u i) (φ i + u i) - Mm (φ i + u i) (φ i + u i) +
            2 * (Mψ + Mg) (φ i + u i) (φ i + u i))) -
          ∑ i, (M one (φ i + u i) - Mm one (φ i + u i) + 2 * (Mψ + Mg) one (φ i + u i)) ^ 2 /
            (M one one - Mm one one + 2 * (Mψ + Mg) one one)) ≤
      B2 + t ^ 3 * (b3 * Y) +
        (∑ i, (Qc (φ i) (φ i) - Qc (φh i) (φh i))) +
        ((∑ i, (Qb (u i) (u i) + 2 * Qc (φh i) (u i) + Rl (φh i) (φh i))) +
          2 * (∑ i, Qc (φ i - φh i) (u i)) +
          (∑ i, (Rl (φ i) (φ i) - Rl (φh i) (φh i))) +
          2 * (∑ i, Rl (φ i) (u i)) +
          (∑ i, Rl (u i) (u i)) +
          (∑ i, Rr (φ i + u i) (φ i + u i)) +
          (∑ i, Qc (u i) (u i))) +
        lam * (∑ i, (Mm (u i) (u i) - 2 * Mψ (u i) (u i))) +
        (2 * lam * (∑ i, Mmψ (φh i) (φh i)) + 4 * lam * (∑ i, Mmψ (φh i) (u i)) +
          2 * lam * (∑ i, Mmψ (u i) (u i))) +
        t ^ 4 * (Inputs.q I 12 t + Inputs.q I 13 t + Inputs.q I 14 t + Inputs.q I 15 t +
          Inputs.q I 16 t + Inputs.q I 17 t) +
        t ^ 2 * I.eps2 t + t ^ 3 * (I.eps3 t - I.F (2 * I.S ^ 3) 0) := by
  have h := TraceCubicSlot.trace_order_cubic B μ D0 P M Mm Mψ Mg Mmψ I t lam ht hS hk1 hlam0 hlam
    hMu Q1 Qh hQ1 hQh psi chi chiW hpsi hd hchi m psiF chiF hm hpsiF hchiF hchii hmass φ φh u one
    hD0 hM hMg heig hnorm horth Jψ Bψχ E hNK hJ hB hdpsi hrchi R L2 hR mE WhatE Lψ Lχ ψt χt hψ hχW
    hψt hχt hg0 hrW hrψ h16 he2 he3 h17 h18 Qa Qb Qc Rl Rr hP ha hb hc hl hmS hψS hmψS B2 hsecond
    β ys hQa hcross hq2
  have hs := cubic_slot A Bc b3 Y t xh yh ht.le hBc hA hb3 hBb hY hYy hunit
  rw [← hcub] at hs
  linarith

/-- Nonvacuous instance of `two_invariant_slope`: `A = −1`, `B = 1`, `b₃ = 1`, unit direction
`x = e₀`, `y = 0`. -/
theorem example_slope :
    |twoInv (-1) 1 (fun i => if i = 0 then 1 else 0) (fun _ => 0)| ≤ 1 * 0 :=
  two_invariant_slope (-1) 1 1 0 _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    le_rfl (by norm_num) (by norm_num)

end Bolza.TraceCubicSlope

run_cmd do
  for n in [``Bolza.TraceCubicSlope.twoInv_of_form, ``Bolza.TraceCubicSlope.amgm3,
      ``Bolza.TraceCubicSlope.pure_bound, ``Bolza.TraceCubicSlope.mixed_bound,
      ``Bolza.TraceCubicSlope.two_invariant_slope, ``Bolza.TraceCubicSlope.twoInv_smul,
      ``Bolza.TraceCubicSlope.cubic_slot, ``Bolza.TraceCubicSlope.trace_order_slope,
      ``Bolza.TraceCubicSlope.example_slope] do
    let info ← Lean.getConstInfo n
    if info.type.hasSorry then Lean.throwError m!"{n}: recovery in TYPE"
    if let some value := info.value? then
      if value.hasSorry then Lean.throwError m!"{n}: recovery in VALUE"

#print axioms Bolza.TraceCubicSlope.twoInv_of_form
#print axioms Bolza.TraceCubicSlope.amgm3
#print axioms Bolza.TraceCubicSlope.pure_bound
#print axioms Bolza.TraceCubicSlope.mixed_bound
#print axioms Bolza.TraceCubicSlope.two_invariant_slope
#print axioms Bolza.TraceCubicSlope.twoInv_smul
#print axioms Bolza.TraceCubicSlope.cubic_slot
#print axioms Bolza.TraceCubicSlope.trace_order_slope
#print axioms Bolza.TraceCubicSlope.example_slope
