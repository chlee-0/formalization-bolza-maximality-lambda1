/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.LinearAlgebra.Matrix.BilinearForm

/-! Form-level trial projection.

The source lemma projects mean-zero, L2-orthonormal trials onto the first eigenspace E.
Here everything is stated with two real bilinear forms on ONE vector space V: an energy
form D and a mass form M, both symmetric, M positive semidefinite. A frame
`E : n → V` is M-orthonormal and satisfies the weak eigen identity
`D (E i) w = Λ * M (E i) w` for EVERY w. `proj` is the M-orthogonal projection onto
its span and `rem v = v - proj v`.

- `deficit_split`: `D v v - Λ M v v = D r r - Λ M r r` with `r = rem v`.
- `rem_gap`/`projection_bounds`: if every r with `M one r = 0` and `M (E i) r = 0`
  satisfies `c M r r ≤ D r r` (the full-H1 gap with cutoff c), then
  `(c-Λ) M r r ≤ D v v - Λ M v v` and the energy bound, for every v with `M one v = 0`.
- `trial_projection`: for trials with `M (v i) (v i) = 1`, `M one (v i) = 0`,
  `∑ D (v i) (v i) ≤ card·U`, `L ≤ Λ ≤ U < c`, with `ε = card·(U-L)`, `γ = c-U`:
  `∑ M (r i) (r i) ≤ ε/γ` and `∑ D (r i) (r i) ≤ ε + U·ε/γ` (the projection errors).
- `projected_gram`: for M-orthonormal trials with `∑ M (r i) (r i) ≤ e2`, every
  coefficient vector c has `(1-e2) ∑ cᵢ² ≤ M (proj x) (proj x)`, `x = ∑ cᵢ vᵢ`
  (source: G ⪰ (1-e²) I).

The projection estimates take the eigenvector identities, the Rayleigh bounds
and the gap on the orthogonal complement as hypotheses. Applications supply
the forms and the corresponding bounds for the surface. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
namespace Bolza.FormTrialProjection

section Projection
variable {V : Type*} [AddCommGroup V] [Module ℝ V] {n : Type*} [Fintype n]

/-- M-orthogonal projection onto the span of the frame E. -/
def proj (M : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (E : n → V) (v : V) : V := ∑ j, M (E j) v • E j

/-- The remainder `v - proj v`. -/
def rem (M : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (E : n → V) (v : V) : V := v - proj M E v

variable (D M : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (E : n → V)

theorem proj_add_rem (v : V) : proj M E v + rem M E v = v := by
  simp [rem]

/-- Any form applied to `proj v` on the left is the frame expansion. -/
theorem form_proj_left (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (v w : V) :
    B (proj M E v) w = ∑ j, M (E j) v * B (E j) w := by
  simp [proj, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]

theorem M_E_proj [DecidableEq n] (hON : ∀ i j, M (E i) (E j) = if i = j then 1 else 0)
    (hMs : ∀ x y, M x y = M y x) (i : n) (v : V) : M (E i) (proj M E v) = M (E i) v := by
  rw [hMs, form_proj_left]
  simp [hON]

theorem M_E_rem [DecidableEq n] (hON : ∀ i j, M (E i) (E j) = if i = j then 1 else 0)
    (hMs : ∀ x y, M x y = M y x) (i : n) (v : V) : M (E i) (rem M E v) = 0 := by
  rw [rem, map_sub, M_E_proj M E hON hMs, sub_self]

theorem D_E_rem [DecidableEq n] (hON : ∀ i j, M (E i) (E j) = if i = j then 1 else 0)
    (hMs : ∀ x y, M x y = M y x) (Λ : ℝ) (heig : ∀ i w, D (E i) w = Λ * M (E i) w)
    (i : n) (v : V) : D (E i) (rem M E v) = 0 := by
  rw [heig, M_E_rem M E hON hMs, mul_zero]

/-- A form vanishing on (E i, rem w) vanishes on (proj v, rem w). -/
theorem form_proj_rem (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (hB : ∀ i w, B (E i) (rem M E w) = 0)
    (v w : V) : B (proj M E v) (rem M E w) = 0 := by
  rw [form_proj_left]
  simp [hB]

/-- The eigen-deficit only sees the remainder. -/
theorem deficit_split [DecidableEq n] (hON : ∀ i j, M (E i) (E j) = if i = j then 1 else 0)
    (hDs : ∀ x y, D x y = D y x) (hMs : ∀ x y, M x y = M y x) (Λ : ℝ)
    (heig : ∀ i w, D (E i) w = Λ * M (E i) w) (v : V) :
    D v v - Λ * M v v = D (rem M E v) (rem M E v) - Λ * M (rem M E v) (rem M E v) := by
  set p := proj M E v
  set r := rem M E v
  have hv : v = p + r := (proj_add_rem M E v).symm
  have hDp : ∀ w, D p w = Λ * M p w := by
    intro w
    rw [form_proj_left, form_proj_left, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [heig]; ring
  have hMpr : M p r = 0 := form_proj_rem M E M (fun i w => M_E_rem M E hON hMs i w) v v
  have hMrp : M r p = 0 := by rw [hMs]; exact hMpr
  have hDpr : D p r = 0 := by rw [hDp, hMpr, mul_zero]
  have hDrp : D r p = 0 := by rw [hDs]; exact hDpr
  rw [hv]
  simp only [map_add, LinearMap.add_apply]
  rw [hDp p, hMpr, hMrp, hDpr, hDrp]
  ring

/-- The mean constraint passes to the remainder when the frame is mean-zero. -/
theorem one_rem (one : V) (hone : ∀ i, M one (E i) = 0) (v : V) (hv : M one v = 0) :
    M one (rem M E v) = 0 := by
  simp [rem, proj, map_sum, map_smul, hone, hv]

/-- Gap transfer to one admissible vector. -/
theorem projection_bounds [DecidableEq n]
    (hON : ∀ i j, M (E i) (E j) = if i = j then 1 else 0)
    (hDs : ∀ x y, D x y = D y x) (hMs : ∀ x y, M x y = M y x) (Λ c : ℝ)
    (hΛ : 0 ≤ Λ) (hc : Λ < c)
    (heig : ∀ i w, D (E i) w = Λ * M (E i) w)
    (one : V) (hone : ∀ i, M one (E i) = 0)
    (hgap : ∀ r, M one r = 0 → (∀ i, M (E i) r = 0) → c * M r r ≤ D r r)
    (v : V) (hv : M one v = 0) :
    (c - Λ) * M (rem M E v) (rem M E v) ≤ D v v - Λ * M v v ∧
      D (rem M E v) (rem M E v) ≤
        (D v v - Λ * M v v) + Λ * ((D v v - Λ * M v v) / (c - Λ)) := by
  have hs := deficit_split D M E hON hDs hMs Λ heig v
  have hg := hgap (rem M E v) (one_rem M E one hone v hv) (fun i => M_E_rem M E hON hMs i v)
  have hcl : 0 < c - Λ := by linarith
  have h1 : (c - Λ) * M (rem M E v) (rem M E v) ≤ D v v - Λ * M v v := by
    rw [hs]; nlinarith
  refine ⟨h1, ?_⟩
  have h2 : M (rem M E v) (rem M E v) ≤ (D v v - Λ * M v v) / (c - Λ) := by
    rw [le_div_iff₀ hcl]; linarith
  have h3 := mul_le_mul_of_nonneg_left h2 hΛ
  linarith

/-- Summed trial projection with the source constants ε = card·(U-L), γ = c-U. -/
theorem trial_projection [DecidableEq n]
    (hON : ∀ i j, M (E i) (E j) = if i = j then 1 else 0)
    (hDs : ∀ x y, D x y = D y x) (hMs : ∀ x y, M x y = M y x)
    (hMpos : ∀ x, 0 ≤ M x x) (Λ c L U : ℝ)
    (hL : L ≤ Λ) (hU : Λ ≤ U) (hUc : U < c) (hΛ : 0 ≤ Λ)
    (heig : ∀ i w, D (E i) w = Λ * M (E i) w)
    (one : V) (hone : ∀ i, M one (E i) = 0)
    (hgap : ∀ r, M one r = 0 → (∀ i, M (E i) r = 0) → c * M r r ≤ D r r)
    (trial : n → V) (hunit : ∀ i, M (trial i) (trial i) = 1)
    (hmean : ∀ i, M one (trial i) = 0)
    (henergy : ∑ i, D (trial i) (trial i) ≤ Fintype.card n * U) :
    let ε := Fintype.card n * (U - L)
    let γ := c - U
    ∑ i, M (rem M E (trial i)) (rem M E (trial i)) ≤ ε / γ ∧
      ∑ i, D (rem M E (trial i)) (rem M E (trial i)) ≤ ε + U * (ε / γ) := by
  intro ε γ
  have hγ : 0 < γ := by simp only [γ]; linarith
  have hb := fun i => projection_bounds D M E hON hDs hMs Λ c hΛ (by linarith) heig one hone
    hgap (trial i) (hmean i)
  have hsplit := fun i => deficit_split D M E hON hDs hMs Λ heig (trial i)
  set m := ∑ i, M (rem M E (trial i)) (rem M E (trial i))
  have hdef : ∑ i, (D (trial i) (trial i) - Λ * M (trial i) (trial i)) ≤ ε := by
    simp only [hunit, mul_one, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
    simp only [ε]
    nlinarith
  have hm0 : 0 ≤ m := Finset.sum_nonneg fun i _ => hMpos _
  have hcm : (c - Λ) * m ≤ ε := by
    calc (c - Λ) * m = ∑ i, (c - Λ) * M (rem M E (trial i)) (rem M E (trial i)) := by
          rw [Finset.mul_sum]
      _ ≤ ∑ i, (D (trial i) (trial i) - Λ * M (trial i) (trial i)) :=
          Finset.sum_le_sum fun i _ => (hb i).1
      _ ≤ ε := hdef
  have hγm : γ * m ≤ ε := by
    have : γ * m ≤ (c - Λ) * m := mul_le_mul_of_nonneg_right (by simp only [γ]; linarith) hm0
    linarith
  have hmb : m ≤ ε / γ := by rw [le_div_iff₀ hγ]; linarith
  refine ⟨hmb, ?_⟩
  have hDsum : ∑ i, D (rem M E (trial i)) (rem M E (trial i)) =
      ∑ i, (D (trial i) (trial i) - Λ * M (trial i) (trial i)) + Λ * m := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hsplit i]; ring
  have hεγ : 0 ≤ ε / γ := le_trans hm0 hmb
  have h1 : Λ * m ≤ U * (ε / γ) :=
    le_trans (mul_le_mul_of_nonneg_left hmb hΛ) (mul_le_mul_of_nonneg_right hU hεγ)
  rw [hDsum]
  linarith

end Projection

section Gram
variable {V : Type*} [AddCommGroup V] [Module ℝ V] {n : Type*} [Fintype n]
variable (M : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)

/-- Cauchy–Schwarz for a symmetric positive semidefinite real bilinear form. -/
theorem psd_cauchy (hP : ∀ x y, M x y = M y x)
    (hpos : ∀ x, 0 ≤ M x x) (a b : V) : M a b ^ 2 ≤ M a a * M b b := by
  have key : ∀ s : ℝ, 0 ≤ M a a - 2 * s * M a b + s ^ 2 * M b b := by
    intro s
    have h := hpos (a - s • b)
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
      smul_eq_mul] at h
    rw [hP b a] at h
    nlinarith [h]
  rcases (hpos b).eq_or_lt with hb | hb
  · have hab : M a b = 0 := by
      by_contra hne
      have h1 := key ((M a a + 1) / (2 * M a b))
      have h2 : 2 * ((M a a + 1) / (2 * M a b)) * M a b = M a a + 1 := by
        field_simp
      rw [← hb] at h1
      linarith
    rw [hab, ← hb]
    simp
  · have h1 := key (M a b / M b b)
    have h2 : (M a a - 2 * (M a b / M b b) * M a b + (M a b / M b b) ^ 2 * M b b) * M b b =
        M a a * M b b - M a b ^ 2 := by
      field_simp
      ring
    nlinarith [mul_nonneg h1 hb.le]

/-- `M (∑ cᵢ rᵢ) (∑ cᵢ rᵢ) ≤ (∑ cᵢ²) (∑ M rᵢ rᵢ)`. -/
theorem combo_le (hP : ∀ x y, M x y = M y x) (hpos : ∀ x, 0 ≤ M x x)
    (r : n → V) (c : n → ℝ) :
    M (∑ i, c i • r i) (∑ i, c i • r i) ≤ (∑ i, c i ^ 2) * ∑ i, M (r i) (r i) := by
  set s : n → ℝ := fun i => Real.sqrt (M (r i) (r i))
  have hentry : ∀ i j, c i * c j * M (r i) (r j) ≤ (|c i| * s i) * (|c j| * s j) := by
    intro i j
    have hab : |M (r i) (r j)| ≤ s i * s j := by
      rw [← Real.sqrt_mul (hpos _)]
      exact Real.abs_le_sqrt (psd_cauchy M hP hpos _ _)
    calc c i * c j * M (r i) (r j) ≤ |c i * c j * M (r i) (r j)| := le_abs_self _
      _ = |c i| * |c j| * |M (r i) (r j)| := by rw [abs_mul, abs_mul]
      _ ≤ |c i| * |c j| * (s i * s j) :=
          mul_le_mul_of_nonneg_left hab (mul_nonneg (abs_nonneg _) (abs_nonneg _))
      _ = (|c i| * s i) * (|c j| * s j) := by ring
  have hexp : M (∑ i, c i • r i) (∑ i, c i • r i) =
      ∑ i, ∑ j, c i * c j * M (r i) (r j) := by
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  have hsq : (∑ i, |c i| * s i) ^ 2 ≤ (∑ i, |c i| ^ 2) * ∑ i, s i ^ 2 :=
    Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  have hs2 : ∀ i, s i ^ 2 = M (r i) (r i) := fun i => Real.sq_sqrt (hpos _)
  rw [hexp]
  calc ∑ i, ∑ j, c i * c j * M (r i) (r j)
      ≤ ∑ i, ∑ j, (|c i| * s i) * (|c j| * s j) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hentry i j
    _ = (∑ i, |c i| * s i) ^ 2 := by rw [sq, Finset.sum_mul_sum]
    _ ≤ (∑ i, |c i| ^ 2) * ∑ i, s i ^ 2 := hsq
    _ = (∑ i, c i ^ 2) * ∑ i, M (r i) (r i) := by simp only [sq_abs, hs2]

variable (E : n → V)

theorem rem_combo (c : n → ℝ) (trial : n → V) :
    rem M E (∑ i, c i • trial i) = ∑ i, c i • rem M E (trial i) := by
  simp only [rem, proj, map_sum, map_smul, smul_eq_mul, smul_sub, Finset.sum_sub_distrib]
  congr 1
  simp_rw [Finset.sum_smul, Finset.smul_sum, smul_smul]
  exact Finset.sum_comm

/-- Gram lower bound for the projected trial frame (source: G ⪰ (1-e²) I). -/
theorem projected_gram [DecidableEq n]
    (hON : ∀ i j, M (E i) (E j) = if i = j then 1 else 0)
    (hMs : ∀ x y, M x y = M y x) (hMpos : ∀ x, 0 ≤ M x x)
    (trial : n → V) (htON : ∀ i j, M (trial i) (trial j) = if i = j then 1 else 0)
    (e2 : ℝ) (hsum : ∑ i, M (rem M E (trial i)) (rem M E (trial i)) ≤ e2)
    (c : n → ℝ) :
    (1 - e2) * ∑ i, c i ^ 2 ≤
      M (proj M E (∑ i, c i • trial i)) (proj M E (∑ i, c i • trial i)) := by
  set x := ∑ i, c i • trial i
  set p := proj M E x
  set r := rem M E x
  have hxx : M x x = ∑ i, c i ^ 2 := by
    simp only [x, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      htON]
    simp [sq]
  have hMpr : M p r = 0 := form_proj_rem M E M (fun i w => M_E_rem M E hON hMs i w) x x
  have hMrp : M r p = 0 := by rw [hMs]; exact hMpr
  have hsplit : M x x = M p p + M r r := by
    have hv : x = p + r := (proj_add_rem M E x).symm
    conv_lhs => rw [hv]
    simp only [map_add, LinearMap.add_apply, hMpr, hMrp]
    ring
  have hr : M r r ≤ (∑ i, c i ^ 2) * e2 := by
    have h := combo_le M hMs hMpos (fun i => rem M E (trial i)) c
    simp only [r, x, rem_combo M E c trial]
    exact le_trans h (mul_le_mul_of_nonneg_left hsum
      (Finset.sum_nonneg fun i _ => sq_nonneg _))
  linarith

end Gram

section Example

/-- Nonvacuous instance: on ℝ² with the dot product as D = M, Λ = 1, frame e₀,
trial e₀ has zero remainder. -/
theorem example_rem :
    rem ((Matrix.toBilin (Pi.basisFun ℝ (Fin 2))) 1) (fun _ : Fin 1 => Pi.single 0 1)
      (Pi.single 0 1 : Fin 2 → ℝ) = 0 := by
  ext k
  fin_cases k <;> simp [rem, proj, Matrix.toBilin_apply, Pi.single_apply]

end Example

end Bolza.FormTrialProjection
