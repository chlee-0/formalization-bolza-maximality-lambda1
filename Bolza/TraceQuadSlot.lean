/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

/-! The directional quadratic slot of the trace numerator at the frozen correctors.

Setting of the Region II argument. Raw kernel coordinates `q = x + iy`, `x, y ∈ ℝ³` (the type `K`). The
degree-two part of the unscaled trace numerator is `N₂ = d + c` with
`d(q) = ∑ᵢ (Q₂^{ν(q)} − λ M₂^{ν(q)})(φᵢ)` and
`c(q) = ∑ᵢ [2 Q₁^{ν(q)}(φᵢ, uᵢ(x)) + a(uᵢ(x), uᵢ(x))]`, `uᵢ(x) = −∑_v x_v χ_{vi}`.

* `diag_form`: a quadratic function on `K` invariant under two double sign flips (acting on both
  blocks), the antipode `(x,y) ↦ (−x,y)` and one signed cyclic permutation has the form
  `Q(e₀,0)|x|² + Q(0,e₀)|y|²`.
* `d_slot`: phase invariance `d(iq) = d(q)` makes the two coefficients equal.
* `c_slot`: `c(0,y) = 0` kills the imaginary block.
* `n2_formula`: `N₂ = (D(|x|² + |y|²) − H_fr|x|²)/3` with `D = ∑_v d(e_v,0)`,
  `H_fr = −∑_v c(e_v,0)`.
* `n2_wp`, `n2_compare`: with `t² = 2W(|x|² + |y|²)`, `X = 2W|x|²/t²`, `Y = 2W|y|²/t²`:
  `N₂/(3t²) = [(D − H_fr)X + DY]/(18W)`, and the two coefficient bounds give
  `N₂ ≤ 3t²(τX + αY)`.
* Realization: `dForm` (each `Q₂^ν(φᵢ)`, `M₂^ν(φᵢ)` a bilinear form in `ν`, `ν` linear in `q`) and
  `cForm` (`Q₁` trilinear, `a` bilinear, `uL` the frozen corrector map) are quadratic
  (`dForm_quad`, `cForm_quad`); `cForm (0,y) = 0` (`cForm_zero_left`); and
  `∑_v cForm(e_v,0) = −H_fr` with the FIXED gain
  `H_fr = ∑_{v,i} [2 Q₁^{ν(e_v,0)}(φᵢ, χ_{vi}) − a(χ_{vi}, χ_{vi})]` (`cForm_basis_sum`).
* `n2_physical`: for `dForm + cForm`, under the invariance hypotheses, the comparison with the
  fixed gain `H_fr`. A lower bound on an optimized resolvent gain `H ≥ H_fr` is not a hypothesis
  and cannot replace `hτ`.

Not here: the B.6 covariance of the true frame, correctors and form coefficients (the invariance
hypotheses), the phase invariance of `m` and `ψ` (hypothesis `hph`), that `dForm + cForm` is the
second-order part of `TraceJGroup.trace_grouped` / `TracePSplit.p_split` on one physical frame,
the frozen-scale lower bound for `H_fr/(18W)` and the upper bound for `D/(18W)` (hypotheses
`hτ`, `hα`), and all numerical values.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
namespace Bolza.TraceQuadSlot

/-- Raw kernel coordinates `q = x + iy`. -/
abbrev K := (Fin 3 → ℝ) × (Fin 3 → ℝ)

/-- A quadratic function on `K`: parallelogram law and degree-two homogeneity. -/
structure IsQuad (Q : K → ℝ) : Prop where
  par : ∀ v w, Q (v + w) + Q (v - w) = 2 * Q v + 2 * Q w
  smul : ∀ (r : ℝ) v, Q (r • v) = r ^ 2 * Q v

/-- Sign change on both blocks. -/
def sflip (s : Fin 3 → ℝ) (v : K) : K := (s * v.1, s * v.2)
/-- The antipode `(x,y) ↦ (−x,y)`. -/
def anti (v : K) : K := (-v.1, v.2)
/-- Signed cyclic permutation of the axes. -/
def rot (ε ε' : Fin 3 → ℝ) (v : K) : K :=
  (fun i => ε i * v.1 (i + 1), fun i => ε' i * v.2 (i + 1))
/-- Multiplication by `i`: `x + iy ↦ −y + ix`. -/
def phase (v : K) : K := (-v.2, v.1)
/-- Basis vector of `ℝ³`. -/
def e (k : Fin 3) : Fin 3 → ℝ := Pi.single k 1
/-- Squared Euclidean norm on `ℝ³`. -/
def sq (x : Fin 3 → ℝ) : ℝ := ∑ i, x i ^ 2
/-- The `k`-th axis component of `q`. -/
def piece (k : Fin 3) (v : K) : K := (Pi.single k (v.1 k), Pi.single k (v.2 k))

/-- The first double sign flip. -/
def s01 : Fin 3 → ℝ := ![-1, -1, 1]
/-- The second double sign flip. -/
def s02 : Fin 3 → ℝ := ![-1, 1, -1]

theorem orth {Q : K → ℝ} (hQ : IsQuad Q) (g : K → K) (hg : ∀ v, Q (g v) = Q v) (v w : K)
    (hvw : g (v + w) = v - w) : Q (v + w) = Q v + Q w := by
  have h1 := hQ.par v w
  have h2 := hg (v + w)
  rw [hvw] at h2
  linarith

theorem pieces (v : K) : v = piece 2 v + (piece 1 v + piece 0 v) := by
  obtain ⟨x, y⟩ := v
  ext i <;> fin_cases i <;> simp [piece]

theorem flip01_pieces (v : K) :
    sflip s01 (piece 2 v + (piece 1 v + piece 0 v)) = piece 2 v - (piece 1 v + piece 0 v) := by
  obtain ⟨x, y⟩ := v
  ext i <;> fin_cases i <;> simp [sflip, piece, s01]

theorem flip02_pieces (v : K) :
    sflip s02 (piece 1 v + piece 0 v) = piece 1 v - piece 0 v := by
  obtain ⟨x, y⟩ := v
  ext i <;> fin_cases i <;> simp [sflip, piece, s02]

theorem piece_split (k : Fin 3) (v : K) :
    piece k v = ((0 : Fin 3 → ℝ), Pi.single k (v.2 k)) + (Pi.single k (v.1 k), (0 : Fin 3 → ℝ)) := by
  ext i <;> simp [piece]

theorem anti_piece (k : Fin 3) (v : K) :
    anti (((0 : Fin 3 → ℝ), Pi.single k (v.2 k)) + (Pi.single k (v.1 k), (0 : Fin 3 → ℝ))) =
      ((0 : Fin 3 → ℝ), Pi.single k (v.2 k)) - (Pi.single k (v.1 k), (0 : Fin 3 → ℝ)) := by
  ext i <;> simp [anti]

theorem single_left (k : Fin 3) (r : ℝ) :
    ((Pi.single k r : Fin 3 → ℝ), (0 : Fin 3 → ℝ)) = r • (e k, (0 : Fin 3 → ℝ)) := by
  ext i
  · by_cases h : i = k <;> simp [e, h]
  · simp

theorem single_right (k : Fin 3) (r : ℝ) :
    ((0 : Fin 3 → ℝ), (Pi.single k r : Fin 3 → ℝ)) = r • ((0 : Fin 3 → ℝ), e k) := by
  ext i
  · simp
  · by_cases h : i = k <;> simp [e, h]

theorem piece_val {Q : K → ℝ} (hQ : IsQuad Q) (ha : ∀ v, Q (anti v) = Q v) (k : Fin 3) (v : K) :
    Q (piece k v) = v.1 k ^ 2 * Q (e k, 0) + v.2 k ^ 2 * Q (0, e k) := by
  rw [piece_split, orth hQ anti ha _ _ (anti_piece k v), single_left, single_right, hQ.smul,
    hQ.smul]
  ring

theorem rot_left (ε ε' : Fin 3 → ℝ) :
    rot ε ε' (e 1, 0) = ε 0 • (e 0, (0 : Fin 3 → ℝ)) ∧
      rot ε ε' (e 2, 0) = ε 1 • (e 1, (0 : Fin 3 → ℝ)) := by
  constructor <;> ext i <;> fin_cases i <;> simp [rot, e]

theorem rot_right (ε ε' : Fin 3 → ℝ) :
    rot ε ε' (0, e 1) = ε' 0 • ((0 : Fin 3 → ℝ), e 0) ∧
      rot ε ε' (0, e 2) = ε' 1 • ((0 : Fin 3 → ℝ), e 1) := by
  constructor <;> ext i <;> fin_cases i <;> simp [rot, e]

/-- The invariant quadratic functions on `K` are `a_x|x|² + a_y|y|²`. -/
theorem diag_form {Q : K → ℝ} (hQ : IsQuad Q) (h01 : ∀ v, Q (sflip s01 v) = Q v)
    (h02 : ∀ v, Q (sflip s02 v) = Q v) (ha : ∀ v, Q (anti v) = Q v)
    (ε ε' : Fin 3 → ℝ) (hε : ∀ i, ε i ^ 2 = 1) (hε' : ∀ i, ε' i ^ 2 = 1)
    (hr : ∀ v, Q (rot ε ε' v) = Q v) (v : K) :
    Q v = Q (e 0, 0) * sq v.1 + Q (0, e 0) * sq v.2 := by
  have hx1 : Q (e 1, 0) = Q (e 0, 0) := by
    rw [← hr, (rot_left ε ε').1, hQ.smul, hε, one_mul]
  have hx2 : Q (e 2, 0) = Q (e 0, 0) := by
    rw [← hr, (rot_left ε ε').2, hQ.smul, hε, one_mul, hx1]
  have hy1 : Q (0, e 1) = Q (0, e 0) := by
    rw [← hr, (rot_right ε ε').1, hQ.smul, hε', one_mul]
  have hy2 : Q (0, e 2) = Q (0, e 0) := by
    rw [← hr, (rot_right ε ε').2, hQ.smul, hε', one_mul, hy1]
  calc Q v = Q (piece 2 v + (piece 1 v + piece 0 v)) := congrArg Q (pieces v)
    _ = Q (piece 2 v) + (Q (piece 1 v) + Q (piece 0 v)) := by
      rw [orth hQ _ h01 _ _ (flip01_pieces v), orth hQ _ h02 _ _ (flip02_pieces v)]
    _ = Q (e 0, 0) * sq v.1 + Q (0, e 0) * sq v.2 := by
      rw [piece_val hQ ha, piece_val hQ ha, piece_val hQ ha, hx1, hx2, hy1, hy2]
      simp only [sq, Fin.sum_univ_three]
      ring

theorem sq_e (k : Fin 3) : sq (e k) = 1 := by
  fin_cases k <;> simp [sq, e, Fin.sum_univ_three]

theorem sq_zero : sq (0 : Fin 3 → ℝ) = 0 := by simp [sq]

/-- The three real basis values coincide. -/
theorem basis_sum {Q : K → ℝ} (hQ : IsQuad Q) (h01 : ∀ v, Q (sflip s01 v) = Q v)
    (h02 : ∀ v, Q (sflip s02 v) = Q v) (ha : ∀ v, Q (anti v) = Q v)
    (ε ε' : Fin 3 → ℝ) (hε : ∀ i, ε i ^ 2 = 1) (hε' : ∀ i, ε' i ^ 2 = 1)
    (hr : ∀ v, Q (rot ε ε' v) = Q v) : ∑ k, Q (e k, 0) = 3 * Q (e 0, 0) := by
  have h : ∀ k, Q (e k, 0) = Q (e 0, 0) := by
    intro k
    rw [diag_form hQ h01 h02 ha ε ε' hε hε' hr (e k, 0)]
    simp only [sq_e, sq_zero]
    ring
  simp only [h, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  norm_num

/-- `d`: with phase invariance both coefficients are `d(e₀,0)`. -/
theorem d_slot {d : K → ℝ} (hd : IsQuad d) (h01 : ∀ v, d (sflip s01 v) = d v)
    (h02 : ∀ v, d (sflip s02 v) = d v) (ha : ∀ v, d (anti v) = d v)
    (ε ε' : Fin 3 → ℝ) (hε : ∀ i, ε i ^ 2 = 1) (hε' : ∀ i, ε' i ^ 2 = 1)
    (hr : ∀ v, d (rot ε ε' v) = d v) (hph : ∀ v, d (phase v) = d v) (v : K) :
    d v = d (e 0, 0) * (sq v.1 + sq v.2) := by
  have hy : d (0, e 0) = d (e 0, 0) := by
    have h1 := hph (0, e 0)
    have h2 : phase ((0 : Fin 3 → ℝ), e 0) = (-1 : ℝ) • (e 0, (0 : Fin 3 → ℝ)) := by
      ext i <;> simp [phase]
    rw [h2, hd.smul] at h1
    linarith
  rw [diag_form hd h01 h02 ha ε ε' hε hε' hr v, hy]
  ring

/-- `c`: `c(0,y) = 0` leaves only the real block. -/
theorem c_slot {c : K → ℝ} (hc : IsQuad c) (h01 : ∀ v, c (sflip s01 v) = c v)
    (h02 : ∀ v, c (sflip s02 v) = c v) (ha : ∀ v, c (anti v) = c v)
    (ε ε' : Fin 3 → ℝ) (hε : ∀ i, ε i ^ 2 = 1) (hε' : ∀ i, ε' i ^ 2 = 1)
    (hr : ∀ v, c (rot ε ε' v) = c v) (hc0 : ∀ y, c (0, y) = 0) (v : K) :
    c v = c (e 0, 0) * sq v.1 := by
  rw [diag_form hc h01 h02 ha ε ε' hε hε' hr v, hc0]
  ring

/-- `N₂ = (D(|x|² + |y|²) − H_fr|x|²)/3`, `D = ∑_v d(e_v,0)`, `H_fr = −∑_v c(e_v,0)`. -/
theorem n2_formula {d c : K → ℝ} (hd : IsQuad d) (hc : IsQuad c)
    (hd01 : ∀ v, d (sflip s01 v) = d v) (hd02 : ∀ v, d (sflip s02 v) = d v)
    (hda : ∀ v, d (anti v) = d v) (hc01 : ∀ v, c (sflip s01 v) = c v)
    (hc02 : ∀ v, c (sflip s02 v) = c v) (hca : ∀ v, c (anti v) = c v)
    (ε ε' : Fin 3 → ℝ) (hε : ∀ i, ε i ^ 2 = 1) (hε' : ∀ i, ε' i ^ 2 = 1)
    (hdr : ∀ v, d (rot ε ε' v) = d v) (hcr : ∀ v, c (rot ε ε' v) = c v)
    (hph : ∀ v, d (phase v) = d v) (hc0 : ∀ y, c (0, y) = 0) (v : K) :
    d v + c v = ((∑ k, d (e k, 0)) * (sq v.1 + sq v.2) - (-∑ k, c (e k, 0)) * sq v.1) / 3 := by
  rw [d_slot hd hd01 hd02 hda ε ε' hε hε' hdr hph v, c_slot hc hc01 hc02 hca ε ε' hε hε' hcr hc0 v,
    basis_sum hd hd01 hd02 hda ε ε' hε hε' hdr, basis_sum hc hc01 hc02 hca ε ε' hε hε' hcr]
  ring

/-- WP normalization: `N₂/(3t²) = [(D − H_fr)X + DY]/(18W)`. -/
theorem n2_wp (N D Hfr W t : ℝ) (x y : Fin 3 → ℝ) (hW : 0 < W)
    (ht : t ^ 2 = 2 * W * (sq x + sq y))
    (hN : N = (D * (sq x + sq y) - Hfr * sq x) / 3) :
    N / (3 * t ^ 2) =
      ((D - Hfr) * (2 * W * sq x / t ^ 2) + D * (2 * W * sq y / t ^ 2)) / (18 * W) := by
  rw [hN]
  field_simp
  rw [ht]
  ring

/-- The directional comparison from the two coefficient bounds. -/
theorem n2_compare (N D Hfr W t τ α : ℝ) (x y : Fin 3 → ℝ) (hW : 0 < W)
    (ht : t ^ 2 = 2 * W * (sq x + sq y)) (htp : 0 < t ^ 2)
    (hN : N = (D * (sq x + sq y) - Hfr * sq x) / 3)
    (hτ : (D - Hfr) / (18 * W) ≤ τ) (hα : D / (18 * W) ≤ α) :
    N ≤ 3 * t ^ 2 * (τ * (2 * W * sq x / t ^ 2) + α * (2 * W * sq y / t ^ 2)) := by
  have hx : 0 ≤ 2 * W * sq x / t ^ 2 := by
    have : 0 ≤ sq x := Finset.sum_nonneg fun i _ => sq_nonneg (x i)
    positivity
  have hy : 0 ≤ 2 * W * sq y / t ^ 2 := by
    have : 0 ≤ sq y := Finset.sum_nonneg fun i _ => sq_nonneg (y i)
    positivity
  have ht0 : t ≠ 0 := by
    rintro rfl
    simp at htp
  have hR : 3 * t ^ 2 * ((D - Hfr) / (18 * W) * (2 * W * sq x / t ^ 2) +
      D / (18 * W) * (2 * W * sq y / t ^ 2)) = ((D - Hfr) * sq x + D * sq y) / 3 := by
    field_simp
    ring
  have key : N = 3 * t ^ 2 * ((D - Hfr) / (18 * W) * (2 * W * sq x / t ^ 2) +
      D / (18 * W) * (2 * W * sq y / t ^ 2)) := by
    rw [hR, hN]
    ring
  rw [key]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact add_le_add (mul_le_mul_of_nonneg_right hτ hx) (mul_le_mul_of_nonneg_right hα hy)

/-! ### Realization of `d` and `c` -/

variable {V Dir : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup Dir] [Module ℝ Dir]

/-- The frozen corrector map `q ↦ uᵢ(x) = −∑_v x_v χ_{vi}` (depends on `x` only). -/
def uL (χ : Fin 3 → Fin 3 → V) (i : Fin 3) : K →ₗ[ℝ] V where
  toFun q := -∑ v, q.1 v • χ v i
  map_add' p q := by
    simp only [Prod.fst_add, Pi.add_apply, add_smul, Finset.sum_add_distrib, neg_add]
  map_smul' r q := by
    simp only [Prod.smul_fst, Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum, smul_neg,
      RingHom.id_apply]

theorem uL_basis (χ : Fin 3 → Fin 3 → V) (i v : Fin 3) : uL χ i (e v, 0) = -χ v i := by
  simp [uL, e, Pi.single_apply]

theorem uL_zero_left (χ : Fin 3 → Fin 3 → V) (i : Fin 3) (y : Fin 3 → ℝ) : uL χ i (0, y) = 0 := by
  simp [uL]

/-- `d(q) = ∑ᵢ (Q₂^{ν(q)}(φᵢ) − λ M₂^{ν(q)}(φᵢ))`, each coefficient bilinear in `ν`. -/
def dForm (ν : K →ₗ[ℝ] Dir) (Q2 M2 : Fin 3 → Dir →ₗ[ℝ] Dir →ₗ[ℝ] ℝ) (lam : ℝ) (q : K) : ℝ :=
  ∑ i, (Q2 i (ν q) (ν q) - lam * M2 i (ν q) (ν q))

/-- `c(q) = ∑ᵢ [2Q₁^{ν(q)}(φᵢ, uᵢ(x)) + a(uᵢ(x), uᵢ(x))]`. -/
def cForm (ν : K →ₗ[ℝ] Dir) (Q1 : Dir →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (a : LinearMap.BilinForm ℝ V)
    (φ : Fin 3 → V) (χ : Fin 3 → Fin 3 → V) (q : K) : ℝ :=
  ∑ i, (2 * Q1 (ν q) (φ i) (uL χ i q) + a (uL χ i q) (uL χ i q))

theorem isQuad_sum (T : Fin 3 → K → ℝ) (hT : ∀ i, IsQuad (T i)) : IsQuad (fun q => ∑ i, T i q) := by
  constructor
  · intro v w
    rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => (hT i).par v w
  · intro r v
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => (hT i).smul r v

theorem dForm_quad (ν : K →ₗ[ℝ] Dir) (Q2 M2 : Fin 3 → Dir →ₗ[ℝ] Dir →ₗ[ℝ] ℝ) (lam : ℝ) :
    IsQuad (dForm ν Q2 M2 lam) := by
  apply isQuad_sum (fun i q => Q2 i (ν q) (ν q) - lam * M2 i (ν q) (ν q))
  intro i
  constructor
  · intro v w
    simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply]
    ring
  · intro r v
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
    ring

theorem cForm_quad (ν : K →ₗ[ℝ] Dir) (Q1 : Dir →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (a : LinearMap.BilinForm ℝ V) (φ : Fin 3 → V) (χ : Fin 3 → Fin 3 → V) :
    IsQuad (cForm ν Q1 a φ χ) := by
  apply isQuad_sum (fun i q => 2 * Q1 (ν q) (φ i) (uL χ i q) + a (uL χ i q) (uL χ i q))
  intro i
  constructor
  · intro v w
    simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply]
    ring
  · intro r v
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
    ring

theorem cForm_zero_left (ν : K →ₗ[ℝ] Dir) (Q1 : Dir →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (a : LinearMap.BilinForm ℝ V) (φ : Fin 3 → V) (χ : Fin 3 → Fin 3 → V) (y : Fin 3 → ℝ) :
    cForm ν Q1 a φ χ (0, y) = 0 := by
  simp [cForm, uL_zero_left]

/-- The fixed-corrector gain `H_fr = ∑_{v,i} [2Q₁^{ν(e_v,0)}(φᵢ, χ_{vi}) − a(χ_{vi}, χ_{vi})]`. -/
def Hfr (ν : K →ₗ[ℝ] Dir) (Q1 : Dir →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (a : LinearMap.BilinForm ℝ V)
    (φ : Fin 3 → V) (χ : Fin 3 → Fin 3 → V) : ℝ :=
  ∑ v, ∑ i, (2 * Q1 (ν (e v, 0)) (φ i) (χ v i) - a (χ v i) (χ v i))

/-- `∑_v c(e_v,0) = −H_fr`, since `uᵢ(e_v) = −χ_{vi}`. -/
theorem cForm_basis_sum (ν : K →ₗ[ℝ] Dir) (Q1 : Dir →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (a : LinearMap.BilinForm ℝ V) (φ : Fin 3 → V) (χ : Fin 3 → Fin 3 → V) :
    ∑ v, cForm ν Q1 a φ χ (e v, 0) = -Hfr ν Q1 a φ χ := by
  simp only [cForm, Hfr, uL_basis, map_neg, LinearMap.neg_apply, neg_neg]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- The physical directional comparison with the FIXED gain `H_fr`: under the invariance
hypotheses (B.6 covariance), phase invariance of `d`, and the two coefficient bounds,
`N₂ = dForm + cForm ≤ 3t²(τX + αY)`. -/
theorem n2_physical (ν : K →ₗ[ℝ] Dir) (Q2 M2 : Fin 3 → Dir →ₗ[ℝ] Dir →ₗ[ℝ] ℝ) (lam : ℝ)
    (Q1 : Dir →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (a : LinearMap.BilinForm ℝ V)
    (φ : Fin 3 → V) (χ : Fin 3 → Fin 3 → V)
    (ε ε' : Fin 3 → ℝ) (hε : ∀ i, ε i ^ 2 = 1) (hε' : ∀ i, ε' i ^ 2 = 1)
    (hd01 : ∀ v, dForm ν Q2 M2 lam (sflip s01 v) = dForm ν Q2 M2 lam v)
    (hd02 : ∀ v, dForm ν Q2 M2 lam (sflip s02 v) = dForm ν Q2 M2 lam v)
    (hda : ∀ v, dForm ν Q2 M2 lam (anti v) = dForm ν Q2 M2 lam v)
    (hdr : ∀ v, dForm ν Q2 M2 lam (rot ε ε' v) = dForm ν Q2 M2 lam v)
    (hph : ∀ v, dForm ν Q2 M2 lam (phase v) = dForm ν Q2 M2 lam v)
    (hc01 : ∀ v, cForm ν Q1 a φ χ (sflip s01 v) = cForm ν Q1 a φ χ v)
    (hc02 : ∀ v, cForm ν Q1 a φ χ (sflip s02 v) = cForm ν Q1 a φ χ v)
    (hca : ∀ v, cForm ν Q1 a φ χ (anti v) = cForm ν Q1 a φ χ v)
    (hcr : ∀ v, cForm ν Q1 a φ χ (rot ε ε' v) = cForm ν Q1 a φ χ v)
    (W t τ α : ℝ) (q : K) (hW : 0 < W) (ht : t ^ 2 = 2 * W * (sq q.1 + sq q.2)) (htp : 0 < t ^ 2)
    (hτ : ((∑ k, dForm ν Q2 M2 lam (e k, 0)) - Hfr ν Q1 a φ χ) / (18 * W) ≤ τ)
    (hα : (∑ k, dForm ν Q2 M2 lam (e k, 0)) / (18 * W) ≤ α) :
    dForm ν Q2 M2 lam q + cForm ν Q1 a φ χ q ≤
      3 * t ^ 2 * (τ * (2 * W * sq q.1 / t ^ 2) + α * (2 * W * sq q.2 / t ^ 2)) := by
  have hN := n2_formula (dForm_quad ν Q2 M2 lam) (cForm_quad ν Q1 a φ χ) hd01 hd02 hda hc01 hc02
    hca ε ε' hε hε' hdr hcr hph (cForm_zero_left ν Q1 a φ χ) q
  rw [cForm_basis_sum, neg_neg] at hN
  exact n2_compare _ _ _ W t τ α q.1 q.2 hW ht htp hN hτ hα

end Bolza.TraceQuadSlot

run_cmd do
  for n in [``Bolza.TraceQuadSlot.diag_form, ``Bolza.TraceQuadSlot.d_slot,
      ``Bolza.TraceQuadSlot.c_slot, ``Bolza.TraceQuadSlot.n2_formula,
      ``Bolza.TraceQuadSlot.n2_wp, ``Bolza.TraceQuadSlot.n2_compare,
      ``Bolza.TraceQuadSlot.dForm_quad, ``Bolza.TraceQuadSlot.cForm_quad,
      ``Bolza.TraceQuadSlot.cForm_zero_left, ``Bolza.TraceQuadSlot.cForm_basis_sum,
      ``Bolza.TraceQuadSlot.n2_physical] do
    let info ← Lean.getConstInfo n
    if info.type.hasSorry then Lean.throwError m!"{n}: recovery in TYPE"
    if let some value := info.value? then
      if value.hasSorry then Lean.throwError m!"{n}: recovery in VALUE"

#print axioms Bolza.TraceQuadSlot.diag_form
#print axioms Bolza.TraceQuadSlot.d_slot
#print axioms Bolza.TraceQuadSlot.c_slot
#print axioms Bolza.TraceQuadSlot.n2_formula
#print axioms Bolza.TraceQuadSlot.n2_wp
#print axioms Bolza.TraceQuadSlot.n2_compare
#print axioms Bolza.TraceQuadSlot.dForm_quad
#print axioms Bolza.TraceQuadSlot.cForm_quad
#print axioms Bolza.TraceQuadSlot.cForm_zero_left
#print axioms Bolza.TraceQuadSlot.cForm_basis_sum
#print axioms Bolza.TraceQuadSlot.n2_physical
