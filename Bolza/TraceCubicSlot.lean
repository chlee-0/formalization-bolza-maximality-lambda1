/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.TraceQuadSlot
public import Bolza.TraceOrderOne

/-! Invariant cubic forms in raw kernel coordinates and the vanishing mixed cubics (algebraic level).

Region II argument: the mixed cubic `2∫(m − 2ψ)∑ᵢφᵢuᵢ dA` vanishes by the phase argument. The
integrated cubic has the two invariants described below, with only frequencies ±1 on
`x = v cos θ`, `y = v sin θ`. Since it vanishes at `x = 0`, both coefficients vanish. The same
argument gives `∑ᵢ Q₂(φᵢ,uᵢ) = 0` using the polarized energy form. Coordinates and actions are
those of `TraceQuadSlot` (`q = x + iy ∈ K = ℝ³ × ℝ³`).

* `cubic_poly`, `cubic_form`: a cubic `C(v) = τ(v,v,v)` (`τ` additive and homogeneous in each
  argument, `IsTri`) invariant under the double flips `s01`, `s02` (both blocks) and the antipode
  `(x,y) ↦ (−x,y)` is `A y₀y₁y₂ + B₀ y₀x₁x₂ + B₁ x₀y₁x₂ + B₂ x₀x₁y₂`, with `A = C(0,𝟙)`,
  `B₀ = C(e₁+e₂, e₀)`, `B₁ = C(e₀+e₂, e₁)`, `B₂ = C(e₀+e₁, e₂)`. Proof: average over the
  eight-element sign group.
* `cubic_cycle`: a signed cyclic permutation `rot ε ε'` gives `B₀ = ε₀ε₁ε'₂ B₂`,
  `B₁ = ε'₀ε₁ε₂ B₀`, `B₂ = ε₀ε'₁ε₂ B₁`.
* `cubic_phase`: if `C(x,y) = ∑ₖ xₖ ℓₖ(x,y)` with every `ℓₖ` invariant under the phase rotations
  `(x,y) ↦ (ax − by, bx + ay)`, `a² + b² = 1`, then `A = 0` and `B₀ + B₁ + B₂ = 0` (the source's
  frequency argument, with the angles `π/2` and `arctan(4/3)`).
* `cubic_zero`: with the cycle and sign products `ε₀ε₁ε'₂ = ε'₀ε₁ε₂ = 1`, `C ≡ 0`.
* Realization: `mixForm ν W φ χ q = ∑ᵢ W(ν q)(ν q)(φᵢ)(uᵢ(x))` for a form `W` bilinear in the
  direction (the polarized mass form `Mm − 2Mψ` with `m, ψ` quadratic in `ν`, or the polarized
  `Q₂`), `uᵢ = uL χ i` the frozen corrector map. `mixForm_tri`, `mixForm_rep` (`ℓₖ` explicit),
  `mixForm_zero`: under the invariance hypotheses and phase invariance of `W ∘ ν`, `mixForm ≡ 0`.
* `cross_zero`: the trace term `∑ᵢ Wq(φᵢ, uᵢ)` is zero when `Wq = W(ν q)(ν q)` and
  `uᵢ = uL χ i q` at the same `q`.
* `trace_order_cubic`: `TraceOrderOne.trace_order_one` with the true mass cross term
  `2λ∑(Mm − 2Mψ)(φᵢ,uᵢ)` and `2∑Q₂(φᵢ,uᵢ)` removed under the two vanishing premises (each is the
  conclusion of `cross_zero`).

Not here: the B.6 covariance of the true frame, correctors and form coefficients (the invariance
hypotheses on `mixForm`), the sign products of the cycle, phase invariance of `m`, `ψ` and the
polarized `Q₂` (`hph`), that the abstract trace forms at the actual direction equal `W(ν q)(ν q)`,
the routing of the remaining cubic terms (trial cubic, `Q₁(uᵢ)`, `2λQ₁(ψ̃,χ̃)`), and all numerical
values. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
namespace Bolza.TraceCubicSlot
open TraceQuadSlot MeasureTheory QuarticBudgetMonotone

/-- Basis vectors of the real block (irreducible: they are atoms for `ring`). -/
@[irreducible] def E (k : Fin 3) : K := (e k, 0)
/-- Basis vectors of the imaginary block (irreducible: they are atoms for `ring`). -/
@[irreducible] def F (k : Fin 3) : K := (0, e k)

/-- Additive and homogeneous in each of three arguments. -/
structure IsTri (τ : K → K → K → ℝ) : Prop where
  add1 : ∀ a a' b c, τ (a + a') b c = τ a b c + τ a' b c
  add2 : ∀ a b b' c, τ a (b + b') c = τ a b c + τ a b' c
  add3 : ∀ a b c c', τ a b (c + c') = τ a b c + τ a b c'
  smul1 : ∀ (r : ℝ) a b c, τ (r • a) b c = r * τ a b c
  smul2 : ∀ (r : ℝ) a b c, τ a (r • b) c = r * τ a b c
  smul3 : ∀ (r : ℝ) a b c, τ a b (r • c) = r * τ a b c

/-- Symmetrization over the six orders. -/
def sym6 (τ : K → K → K → ℝ) (a b c : K) : ℝ :=
  τ a b c + τ a c b + τ b a c + τ b c a + τ c a b + τ c b a

theorem vec_expand (x y : Fin 3 → ℝ) : ((x, y) : K) =
    x 0 • E 0 + x 1 • E 1 + x 2 • E 2 + y 0 • F 0 + y 1 • F 1 + y 2 • F 2 := by
  ext i <;> fin_cases i <;> simp [E, F, e]

theorem f1_exp (x y : Fin 3 → ℝ) : sflip s01 (x, y) =
    (-x 0) • E 0 + (-x 1) • E 1 + x 2 • E 2 + (-y 0) • F 0 + (-y 1) • F 1 + y 2 • F 2 := by
  ext i <;> fin_cases i <;> simp [sflip, s01, E, F, e]

theorem f2_exp (x y : Fin 3 → ℝ) : sflip s02 (x, y) =
    (-x 0) • E 0 + x 1 • E 1 + (-x 2) • E 2 + (-y 0) • F 0 + y 1 • F 1 + (-y 2) • F 2 := by
  ext i <;> fin_cases i <;> simp [sflip, s02, E, F, e]

theorem f3_exp (x y : Fin 3 → ℝ) : anti (x, y) =
    (-x 0) • E 0 + (-x 1) • E 1 + (-x 2) • E 2 + y 0 • F 0 + y 1 • F 1 + y 2 • F 2 := by
  ext i <;> fin_cases i <;> simp [anti, E, F, e]

theorem f12_exp (x y : Fin 3 → ℝ) : sflip s01 (sflip s02 (x, y)) =
    x 0 • E 0 + (-x 1) • E 1 + (-x 2) • E 2 + y 0 • F 0 + (-y 1) • F 1 + (-y 2) • F 2 := by
  ext i <;> fin_cases i <;> simp [sflip, s01, s02, E, F, e]

theorem f13_exp (x y : Fin 3 → ℝ) : sflip s01 (anti (x, y)) =
    x 0 • E 0 + x 1 • E 1 + (-x 2) • E 2 + (-y 0) • F 0 + (-y 1) • F 1 + y 2 • F 2 := by
  ext i <;> fin_cases i <;> simp [sflip, anti, s01, E, F, e]

theorem f23_exp (x y : Fin 3 → ℝ) : sflip s02 (anti (x, y)) =
    x 0 • E 0 + (-x 1) • E 1 + x 2 • E 2 + (-y 0) • F 0 + y 1 • F 1 + (-y 2) • F 2 := by
  ext i <;> fin_cases i <;> simp [sflip, anti, s02, E, F, e]

theorem f123_exp (x y : Fin 3 → ℝ) : sflip s01 (sflip s02 (anti (x, y))) =
    (-x 0) • E 0 + x 1 • E 1 + x 2 • E 2 + y 0 • F 0 + (-y 1) • F 1 + (-y 2) • F 2 := by
  ext i <;> fin_cases i <;> simp [sflip, anti, s01, s02, E, F, e]

set_option maxHeartbeats 4000000 in
/-- The invariant cubic polynomial in coordinates. The final `linear_combination` normalizes the
eight sign images of a 216-term expansion, so this one proof gets a larger heartbeat budget. -/
theorem cubic_poly {τ : K → K → K → ℝ} (hτ : IsTri τ)
    (h1 : ∀ v, τ (sflip s01 v) (sflip s01 v) (sflip s01 v) = τ v v v)
    (h2 : ∀ v, τ (sflip s02 v) (sflip s02 v) (sflip s02 v) = τ v v v)
    (h3 : ∀ v, τ (anti v) (anti v) (anti v) = τ v v v) (x y : Fin 3 → ℝ) :
    τ (x, y) (x, y) (x, y) =
      y 0 * y 1 * y 2 * sym6 τ (F 0) (F 1) (F 2) + y 0 * x 1 * x 2 * sym6 τ (F 0) (E 1) (E 2) +
        x 0 * y 1 * x 2 * sym6 τ (E 0) (F 1) (E 2) + x 0 * x 1 * y 2 * sym6 τ (E 0) (E 1) (F 2) := by
  have g1 := h1 (x, y)
  have g2 := h2 (x, y)
  have g3 := h3 (x, y)
  have g12 := (h1 (sflip s02 (x, y))).trans (h2 (x, y))
  have g13 := (h1 (anti (x, y))).trans (h3 (x, y))
  have g23 := (h2 (anti (x, y))).trans (h3 (x, y))
  have g123 := (h1 (sflip s02 (anti (x, y)))).trans ((h2 (anti (x, y))).trans (h3 (x, y)))
  rw [f1_exp] at g1
  rw [f2_exp] at g2
  rw [f3_exp] at g3
  rw [f12_exp] at g12
  rw [f13_exp] at g13
  rw [f23_exp] at g23
  rw [f123_exp] at g123
  rw [vec_expand x y] at g1 g2 g3 g12 g13 g23 g123 ⊢
  simp only [sym6, hτ.add1, hτ.add2, hτ.add3, hτ.smul1, hτ.smul2,
    hτ.smul3] at g1 g2 g3 g12 g13 g23 g123 ⊢
  linear_combination (-1 / 8 : ℝ) * (g1 + g2 + g3 + g12 + g13 + g23 + g123)

/-- The cubic `C(v) = τ(v,v,v)`. -/
def cub (τ : K → K → K → ℝ) (v : K) : ℝ := τ v v v

/-- The invariant cubic in terms of its values: `A y₀y₁y₂ + B₀ y₀x₁x₂ + B₁ x₀y₁x₂ + B₂ x₀x₁y₂`. -/
theorem cubic_form {τ : K → K → K → ℝ} (hτ : IsTri τ)
    (h1 : ∀ v, τ (sflip s01 v) (sflip s01 v) (sflip s01 v) = τ v v v)
    (h2 : ∀ v, τ (sflip s02 v) (sflip s02 v) (sflip s02 v) = τ v v v)
    (h3 : ∀ v, τ (anti v) (anti v) (anti v) = τ v v v) (v : K) :
    cub τ v = cub τ (0, fun _ => 1) * (v.2 0 * v.2 1 * v.2 2) +
      cub τ (e 1 + e 2, e 0) * (v.2 0 * v.1 1 * v.1 2) +
      cub τ (e 0 + e 2, e 1) * (v.1 0 * v.2 1 * v.1 2) +
      cub τ (e 0 + e 1, e 2) * (v.1 0 * v.1 1 * v.2 2) := by
  obtain ⟨x, y⟩ := v
  simp only [cub]
  rw [cubic_poly hτ h1 h2 h3 x y, cubic_poly hτ h1 h2 h3 0 (fun _ => 1),
    cubic_poly hτ h1 h2 h3 (e 1 + e 2) (e 0), cubic_poly hτ h1 h2 h3 (e 0 + e 2) (e 1),
    cubic_poly hτ h1 h2 h3 (e 0 + e 1) (e 2)]
  simp [e]
  ring

/-- The signed cycle relates the three mixed coefficients. -/
theorem cubic_cycle {τ : K → K → K → ℝ} (hτ : IsTri τ)
    (h1 : ∀ v, τ (sflip s01 v) (sflip s01 v) (sflip s01 v) = τ v v v)
    (h2 : ∀ v, τ (sflip s02 v) (sflip s02 v) (sflip s02 v) = τ v v v)
    (h3 : ∀ v, τ (anti v) (anti v) (anti v) = τ v v v)
    (ε ε' : Fin 3 → ℝ) (hr : ∀ v, cub τ (rot ε ε' v) = cub τ v) :
    cub τ (e 1 + e 2, e 0) = ε 0 * ε 1 * ε' 2 * cub τ (e 0 + e 1, e 2) ∧
      cub τ (e 0 + e 2, e 1) = ε' 0 * ε 1 * ε 2 * cub τ (e 1 + e 2, e 0) ∧
      cub τ (e 0 + e 1, e 2) = ε 0 * ε' 1 * ε 2 * cub τ (e 0 + e 2, e 1) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← hr, cubic_form hτ h1 h2 h3 (rot ε ε' (e 1 + e 2, e 0))]
    simp [rot, e]
    ring
  · rw [← hr, cubic_form hτ h1 h2 h3 (rot ε ε' (e 0 + e 2, e 1))]
    simp [rot, e]
    ring
  · rw [← hr, cubic_form hτ h1 h2 h3 (rot ε ε' (e 0 + e 1, e 2))]
    simp [rot, e]
    ring

/-- The phase rotation `x + iy ↦ (a + ib)(x + iy)`. -/
def prot (a b : ℝ) (v : K) : K := (a • v.1 - b • v.2, b • v.1 + a • v.2)

/-- The source's frequency argument: a cubic `∑ₖ xₖ ℓₖ` with phase-invariant `ℓₖ` has `A = 0` and
`B₀ + B₁ + B₂ = 0`. -/
theorem cubic_phase {τ : K → K → K → ℝ} (hτ : IsTri τ)
    (h1 : ∀ v, τ (sflip s01 v) (sflip s01 v) (sflip s01 v) = τ v v v)
    (h2 : ∀ v, τ (sflip s02 v) (sflip s02 v) (sflip s02 v) = τ v v v)
    (h3 : ∀ v, τ (anti v) (anti v) (anti v) = τ v v v)
    (ℓ : Fin 3 → K → ℝ) (hrep : ∀ v, cub τ v = ∑ k, v.1 k * ℓ k v)
    (hph : ∀ k (a b : ℝ) v, a ^ 2 + b ^ 2 = 1 → ℓ k (prot a b v) = ℓ k v) :
    cub τ (0, fun _ => 1) = 0 ∧
      cub τ (e 1 + e 2, e 0) + cub τ (e 0 + e 2, e 1) + cub τ (e 0 + e 1, e 2) = 0 := by
  have hA : cub τ (0, fun _ => 1) = 0 := by
    rw [hrep]
    simp
  refine ⟨hA, ?_⟩
  -- the real point `(𝟙, 0)` and its phase rotation by `(3/5, 4/5)`
  have hrot : ((3 / 5 : ℝ) • (fun _ => (1 : ℝ)), (4 / 5 : ℝ) • (fun _ => (1 : ℝ))) =
      prot (3 / 5) (4 / 5) ((fun _ => (1 : ℝ)), (0 : Fin 3 → ℝ)) := by
    simp [prot]
  have hK : cub τ ((fun _ => (1 : ℝ)), (0 : Fin 3 → ℝ)) = 0 := by
    rw [cubic_form hτ h1 h2 h3]
    simp
  have hP := cubic_form hτ h1 h2 h3
    ((3 / 5 : ℝ) • (fun _ => (1 : ℝ)), (4 / 5 : ℝ) • (fun _ => (1 : ℝ)))
  rw [hrep, hrot] at hP
  have hl : ∀ k, ℓ k (prot (3 / 5) (4 / 5) ((fun _ => (1 : ℝ)), (0 : Fin 3 → ℝ))) =
      ℓ k ((fun _ => (1 : ℝ)), (0 : Fin 3 → ℝ)) := fun k => hph k _ _ _ (by norm_num)
  simp only [hl] at hP
  rw [hrep] at hK
  simp only [prot, hA] at hP hK
  simp at hP hK
  have hK' : ∑ k, ℓ k ((fun _ => (1 : ℝ)), (0 : Fin 3 → ℝ)) = 0 := by simpa using hK
  rw [← Finset.mul_sum, hK'] at hP
  nlinarith [hP]

/-- With the cycle and unit sign products the invariant phase cubic is zero. -/
theorem cubic_zero {τ : K → K → K → ℝ} (hτ : IsTri τ)
    (h1 : ∀ v, τ (sflip s01 v) (sflip s01 v) (sflip s01 v) = τ v v v)
    (h2 : ∀ v, τ (sflip s02 v) (sflip s02 v) (sflip s02 v) = τ v v v)
    (h3 : ∀ v, τ (anti v) (anti v) (anti v) = τ v v v)
    (ε ε' : Fin 3 → ℝ) (hr : ∀ v, cub τ (rot ε ε' v) = cub τ v)
    (hs0 : ε 0 * ε 1 * ε' 2 = 1) (hs1 : ε' 0 * ε 1 * ε 2 = 1)
    (ℓ : Fin 3 → K → ℝ) (hrep : ∀ v, cub τ v = ∑ k, v.1 k * ℓ k v)
    (hph : ∀ k (a b : ℝ) v, a ^ 2 + b ^ 2 = 1 → ℓ k (prot a b v) = ℓ k v) (v : K) :
    cub τ v = 0 := by
  obtain ⟨hA, hB⟩ := cubic_phase hτ h1 h2 h3 ℓ hrep hph
  obtain ⟨c0, c1, -⟩ := cubic_cycle hτ h1 h2 h3 ε ε' hr
  rw [hs0, one_mul] at c0
  rw [hs1, one_mul] at c1
  have hB0 : cub τ (e 1 + e 2, e 0) = 0 := by linarith
  rw [cubic_form hτ h1 h2 h3 v, hA, hB0, ← c0, c1, hB0]
  ring

/-! ### Realization -/

variable {V Dir : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup Dir] [Module ℝ Dir]

/-- The trilinear form behind the mixed cubic. -/
def mixTri (ν : K →ₗ[ℝ] Dir) (W : Dir →ₗ[ℝ] Dir →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (φ : Fin 3 → V)
    (χ : Fin 3 → Fin 3 → V) (p q r : K) : ℝ :=
  ∑ i, W (ν p) (ν q) (φ i) (uL χ i r)

/-- The mixed cubic `∑ᵢ W(ν q)(ν q)(φᵢ, uᵢ(x))`. -/
def mixForm (ν : K →ₗ[ℝ] Dir) (W : Dir →ₗ[ℝ] Dir →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (φ : Fin 3 → V)
    (χ : Fin 3 → Fin 3 → V) (q : K) : ℝ :=
  ∑ i, W (ν q) (ν q) (φ i) (uL χ i q)

theorem mixForm_cub (ν : K →ₗ[ℝ] Dir) (W : Dir →ₗ[ℝ] Dir →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (φ : Fin 3 → V) (χ : Fin 3 → Fin 3 → V) (q : K) :
    mixForm ν W φ χ q = cub (mixTri ν W φ χ) q := rfl

theorem mixForm_tri (ν : K →ₗ[ℝ] Dir) (W : Dir →ₗ[ℝ] Dir →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (φ : Fin 3 → V) (χ : Fin 3 → Fin 3 → V) : IsTri (mixTri ν W φ χ) := by
  constructor <;> intros <;>
    simp only [mixTri, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      Finset.sum_add_distrib, Finset.mul_sum]

/-- The phase-invariant coefficients `ℓₖ(q) = −∑ᵢ W(ν q)(ν q)(φᵢ, χ_{ki})`. -/
def mixEll (ν : K →ₗ[ℝ] Dir) (W : Dir →ₗ[ℝ] Dir →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (φ : Fin 3 → V)
    (χ : Fin 3 → Fin 3 → V) (k : Fin 3) (q : K) : ℝ :=
  -∑ i, W (ν q) (ν q) (φ i) (χ k i)

theorem mixForm_rep (ν : K →ₗ[ℝ] Dir) (W : Dir →ₗ[ℝ] Dir →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (φ : Fin 3 → V) (χ : Fin 3 → Fin 3 → V) (q : K) :
    cub (mixTri ν W φ χ) q = ∑ k, q.1 k * mixEll ν W φ χ k q := by
  simp only [cub, mixTri, mixEll, uL, LinearMap.coe_mk, AddHom.coe_mk, map_neg, map_sum, map_smul,
    smul_eq_mul, Finset.sum_neg_distrib, mul_neg, Finset.mul_sum]
  rw [Finset.sum_comm]

/-- The mixed cubic vanishes: B.6 invariance, unit cycle sign products and phase invariance of
`W ∘ ν`. -/
theorem mixForm_zero (ν : K →ₗ[ℝ] Dir) (W : Dir →ₗ[ℝ] Dir →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (φ : Fin 3 → V) (χ : Fin 3 → Fin 3 → V)
    (h1 : ∀ v, mixForm ν W φ χ (sflip s01 v) = mixForm ν W φ χ v)
    (h2 : ∀ v, mixForm ν W φ χ (sflip s02 v) = mixForm ν W φ χ v)
    (h3 : ∀ v, mixForm ν W φ χ (anti v) = mixForm ν W φ χ v)
    (ε ε' : Fin 3 → ℝ) (hr : ∀ v, mixForm ν W φ χ (rot ε ε' v) = mixForm ν W φ χ v)
    (hs0 : ε 0 * ε 1 * ε' 2 = 1) (hs1 : ε' 0 * ε 1 * ε 2 = 1)
    (hph : ∀ (a b : ℝ) v, a ^ 2 + b ^ 2 = 1 → W (ν (prot a b v)) (ν (prot a b v)) = W (ν v) (ν v))
    (q : K) : mixForm ν W φ χ q = 0 := by
  rw [mixForm_cub]
  refine cubic_zero (mixForm_tri ν W φ χ) h1 h2 h3 ε ε' hr hs0 hs1 (mixEll ν W φ χ)
    (mixForm_rep ν W φ χ) ?_ q
  intro k a b v hab
  simp only [mixEll, hph a b v hab]

/-- The trace cross term `∑ᵢ Wq(φᵢ, uᵢ)` is zero when `Wq = W(ν q)(ν q)` and `uᵢ = uL χ i q`. -/
theorem cross_zero (ν : K →ₗ[ℝ] Dir) (W : Dir →ₗ[ℝ] Dir →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (φ : Fin 3 → V) (χ : Fin 3 → Fin 3 → V)
    (h1 : ∀ v, mixForm ν W φ χ (sflip s01 v) = mixForm ν W φ χ v)
    (h2 : ∀ v, mixForm ν W φ χ (sflip s02 v) = mixForm ν W φ χ v)
    (h3 : ∀ v, mixForm ν W φ χ (anti v) = mixForm ν W φ χ v)
    (ε ε' : Fin 3 → ℝ) (hr : ∀ v, mixForm ν W φ χ (rot ε ε' v) = mixForm ν W φ χ v)
    (hs0 : ε 0 * ε 1 * ε' 2 = 1) (hs1 : ε' 0 * ε 1 * ε 2 = 1)
    (hph : ∀ (a b : ℝ) v, a ^ 2 + b ^ 2 = 1 → W (ν (prot a b v)) (ν (prot a b v)) = W (ν v) (ν v))
    (q : K) (Wq : LinearMap.BilinForm ℝ V) (hWq : ∀ v w, Wq v w = W (ν q) (ν q) v w)
    (u : Fin 3 → V) (hu : ∀ i, u i = uL χ i q) :
    ∑ i, Wq (φ i) (u i) = 0 := by
  have h := mixForm_zero ν W φ χ h1 h2 h3 ε ε' hr hs0 hs1 hph q
  simp only [mixForm] at h
  simp only [hWq, hu]
  exact h

/-- `trace_order_one` with the true mass cross term and `2∑Q₂(φᵢ,uᵢ)` removed. -/
theorem trace_order_cubic {V : Type*} [AddCommGroup V] [Module ℝ V]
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
    (hq2 : ∑ i, Qb (φ i) (u i) = 0) :
    (∑ i, (D0 (φ i + u i) (φ i + u i) + P (φ i + u i) (φ i + u i))) -
        lam * ((∑ i, (M (φ i + u i) (φ i + u i) - Mm (φ i + u i) (φ i + u i) +
            2 * (Mψ + Mg) (φ i + u i) (φ i + u i))) -
          ∑ i, (M one (φ i + u i) - Mm one (φ i + u i) + 2 * (Mψ + Mg) one (φ i + u i)) ^ 2 /
            (M one one - Mm one one + 2 * (Mψ + Mg) one one)) ≤
      B2 +
        ((∑ i, Qc (φh i) (φh i)) + (∑ i, (Qc (φ i) (φ i) - Qc (φh i) (φh i))) +
          (∑ i, Qa (u i) (u i))) +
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
        2 * lam * Q1 ψt χt +
        t ^ 4 * (Inputs.q I 12 t + Inputs.q I 13 t + Inputs.q I 14 t + Inputs.q I 15 t +
          Inputs.q I 16 t + Inputs.q I 17 t) +
        t ^ 2 * I.eps2 t + t ^ 3 * (I.eps3 t - I.F (2 * I.S ^ 3) 0) := by
  have h := TraceOrderOne.trace_order_one B μ D0 P M Mm Mψ Mg Mmψ I t lam ht hS hk1 hlam0 hlam hMu
    Q1 Qh hQ1 hQh psi chi chiW hpsi hd hchi m psiF chiF hm hpsiF hchiF hchii hmass φ φh u one hD0
    hM hMg heig hnorm horth Jψ Bψχ E hNK hJ hB hdpsi hrchi R L2 hR mE WhatE Lψ Lχ ψt χt hψ hχW hψt
    hχt hg0 hrW hrψ h16 he2 he3 h17 h18 Qa Qb Qc Rl Rr hP ha hb hc hl hmS hψS hmψS B2 hsecond β ys
    hQa
  have hc0 : ∑ i, (Mm (φ i) (u i) - 2 * Mψ (φ i) (u i)) = 0 := by
    rw [← hcross]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [two_smul]
    ring
  have hs : ∑ i, (2 * Qb (φ i) (u i) + Qa (u i) (u i)) = ∑ i, Qa (u i) (u i) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hq2, mul_zero, zero_add]
  rw [hc0, hs] at h
  linarith

end Bolza.TraceCubicSlot

run_cmd do
  for n in [``Bolza.TraceCubicSlot.cubic_poly, ``Bolza.TraceCubicSlot.cubic_form,
      ``Bolza.TraceCubicSlot.cubic_cycle, ``Bolza.TraceCubicSlot.cubic_phase,
      ``Bolza.TraceCubicSlot.cubic_zero, ``Bolza.TraceCubicSlot.mixForm_tri,
      ``Bolza.TraceCubicSlot.mixForm_rep, ``Bolza.TraceCubicSlot.mixForm_zero,
      ``Bolza.TraceCubicSlot.cross_zero, ``Bolza.TraceCubicSlot.trace_order_cubic] do
    let info ← Lean.getConstInfo n
    if info.type.hasSorry then Lean.throwError m!"{n}: recovery in TYPE"
    if let some value := info.value? then
      if value.hasSorry then Lean.throwError m!"{n}: recovery in VALUE"

#print axioms Bolza.TraceCubicSlot.cubic_poly
#print axioms Bolza.TraceCubicSlot.cubic_form
#print axioms Bolza.TraceCubicSlot.cubic_cycle
#print axioms Bolza.TraceCubicSlot.cubic_phase
#print axioms Bolza.TraceCubicSlot.cubic_zero
#print axioms Bolza.TraceCubicSlot.mixForm_tri
#print axioms Bolza.TraceCubicSlot.mixForm_rep
#print axioms Bolza.TraceCubicSlot.mixForm_zero
#print axioms Bolza.TraceCubicSlot.cross_zero
#print axioms Bolza.TraceCubicSlot.trace_order_cubic
