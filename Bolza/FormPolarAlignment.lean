/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.FormTrialProjection
public import Mathlib.Analysis.Matrix.Spectrum

/-! Form-level polar (Löwdin) alignment for the trial projection lemma.

Setting of `FormTrialProjection`: an energy form D and a mass form M on ONE real vector
space, both symmetric, M positive semidefinite; an M-orthonormal frame `E` with the weak
eigen identity `D (E i) x = Λ M (E i) x` for EVERY x. For M-orthonormal trials put
`w j = proj (trial j)`, `v j = rem (trial j)` and `s = ∑ M (v j) (v j)`.

* `gram_split`: the Gram matrix of w is `1 - R`, R the Gram matrix of v.
* `Diag`, `diagOf`: an orthogonal diagonalization `G = O diag d Oᵀ` (Mathlib spectral
  theorem); `polar S = O diag (d^{-1/2}) Oᵀ` is symmetric and `Cᵀ G C = 1` when d > 0.
  This C is the source's G^{-1/2}.
* `polar_alignment`: if `s < 1`, the frame `Φ i = ∑ j, C j i • w j` is M-orthonormal,
  satisfies the same eigen identity, is mean-zero when E is, lies in the span of E, and
  `∑ M (Φ i - trial i) ≤ s + s²`, `∑ D (Φ i - trial i) ≤ ∑ D (v i) + Λ s²`.

The bound uses `∑ (1 - √dₖ)² ≤ ∑ (1 - dₖ)² ≤ (∑ (1 - dₖ))² = s²`. No surface, eigenspace
or numerical input is assumed here; the native adapter is separate. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
namespace Bolza.FormPolarAlignment
open Matrix Bolza.FormTrialProjection

section Combo
variable {V : Type*} [AddCommGroup V] [Module ℝ V] {n : Type*} [Fintype n] [DecidableEq n]

/-- Column combination `(w A) i = ∑ j, A j i • w j` (source: Φ = W·A). -/
def combo (w : n → V) (A : Matrix n n ℝ) (i : n) : V := ∑ j, A j i • w j

/-- Gram matrix of a family under a bilinear form. -/
def gramM (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (w : n → V) : Matrix n n ℝ :=
  Matrix.of fun i j => B (w i) (w j)

omit [DecidableEq n] in
theorem gram_combo (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (w : n → V) (A : Matrix n n ℝ) :
    gramM B (combo w A) = Aᵀ * gramM B w * A := by
  ext i k
  simp only [gramM, combo, Matrix.of_apply, map_sum, map_smul, LinearMap.sum_apply,
    LinearMap.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.transpose_apply,
    Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
  ring

omit [DecidableEq n] in
theorem combo_sub (w : n → V) (A B : Matrix n n ℝ) (i : n) :
    combo w (A - B) i = combo w A i - combo w B i := by
  simp [combo, sub_smul, Finset.sum_sub_distrib]

theorem combo_one (w : n → V) (i : n) : combo w 1 i = w i := by
  simp [combo, Matrix.one_apply, ite_smul]

omit [DecidableEq n] in
theorem trace_gramM (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (w : n → V) :
    trace (gramM B w) = ∑ i, B (w i) (w i) := by
  simp [trace, gramM]

end Combo

section Diagonalization
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- An orthogonal diagonalization `G = O diag d Oᵀ`. -/
structure Diag (G : Matrix n n ℝ) where
  O : Matrix n n ℝ
  d : n → ℝ
  left : Oᵀ * O = 1
  right : O * Oᵀ = 1
  eq : G = O * diagonal d * Oᵀ

/-- The diagonalization supplied by Mathlib's spectral theorem. -/
def diagOf {G : Matrix n n ℝ} (hG : G.IsHermitian) : Diag G where
  O := (hG.eigenvectorUnitary : Matrix n n ℝ)
  d := hG.eigenvalues
  left := by
    have h := Unitary.coe_star_mul_self hG.eigenvectorUnitary
    simpa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using h
  right := by
    have h := Unitary.coe_mul_star_self hG.eigenvectorUnitary
    simpa [Unitary.coe_star, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
      using h
  eq := by
    have h := hG.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at h
    simpa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using h

variable {G : Matrix n n ℝ} (S : Diag G)

theorem cancel (X : Matrix n n ℝ) : S.Oᵀ * (S.O * X) = X := by
  rw [← Matrix.mul_assoc, S.left, Matrix.one_mul]

theorem rotate : S.Oᵀ * G * S.O = diagonal S.d := by
  have h : ∀ X : Matrix n n ℝ, X = S.O * diagonal S.d * S.Oᵀ →
      S.Oᵀ * X * S.O = diagonal S.d := by
    intro X hX
    rw [hX]
    simp only [Matrix.mul_assoc, cancel, S.left, Matrix.mul_one]
  exact h G S.eq

theorem trace_conj (X : Matrix n n ℝ) : trace (S.O * X * S.Oᵀ) = trace X := by
  rw [trace_mul_cycle, S.left, Matrix.one_mul]

/-- `(O f Oᵀ)ᵀ G (O g Oᵀ) = O (f d g) Oᵀ`. -/
theorem sandwich (f g : n → ℝ) :
    (S.O * diagonal f * S.Oᵀ)ᵀ * G * (S.O * diagonal g * S.Oᵀ) =
      S.O * diagonal (fun k => f k * S.d k * g k) * S.Oᵀ := by
  have h : ∀ X : Matrix n n ℝ, X = S.O * diagonal S.d * S.Oᵀ →
      (S.O * diagonal f * S.Oᵀ)ᵀ * X * (S.O * diagonal g * S.Oᵀ) =
        S.O * diagonal (fun k => f k * S.d k * g k) * S.Oᵀ := by
    intro X hX
    rw [hX]
    simp only [transpose_mul, transpose_transpose, diagonal_transpose, Matrix.mul_assoc,
      cancel]
    congr 1
    simp only [← Matrix.mul_assoc, diagonal_mul_diagonal, mul_assoc]
  exact h G S.eq

omit [DecidableEq n] in
theorem inv_sqrt_scalar {x : ℝ} (hx : 0 < x) :
    (Real.sqrt x)⁻¹ * x * (Real.sqrt x)⁻¹ = 1 := by
  have hs : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have hm : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx.le
  set r := Real.sqrt x
  rw [← hm]
  field_simp

omit [DecidableEq n] in
theorem defect_scalar {x : ℝ} (hx : 0 < x) :
    ((Real.sqrt x)⁻¹ - 1) * x * ((Real.sqrt x)⁻¹ - 1) = (1 - Real.sqrt x) ^ 2 := by
  have hs : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have hm : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx.le
  set r := Real.sqrt x
  rw [← hm]
  field_simp

/-- The symmetric inverse square root `O diag (d^{-1/2}) Oᵀ`. -/
def polar : Matrix n n ℝ := S.O * diagonal (fun k => (Real.sqrt (S.d k))⁻¹) * S.Oᵀ

theorem polar_transpose : (polar S)ᵀ = polar S := by
  simp [polar, transpose_mul, Matrix.mul_assoc]

theorem polar_congruence (hd : ∀ k, 0 < S.d k) : (polar S)ᵀ * G * polar S = 1 := by
  rw [polar, sandwich]
  have h : (fun k => (Real.sqrt (S.d k))⁻¹ * S.d k * (Real.sqrt (S.d k))⁻¹) = fun _ => 1 := by
    funext k
    exact inv_sqrt_scalar (hd k)
  rw [h, diagonal_one, Matrix.mul_one, S.right]

theorem polar_sub_one :
    polar S - 1 = S.O * diagonal (fun k => (Real.sqrt (S.d k))⁻¹ - 1) * S.Oᵀ := by
  have h1 : (1 : Matrix n n ℝ) = S.O * diagonal (fun _ => (1 : ℝ)) * S.Oᵀ := by
    rw [diagonal_one, Matrix.mul_one, S.right]
  conv_lhs => rw [h1]
  rw [polar, ← Matrix.sub_mul, ← Matrix.mul_sub, diagonal_sub]

/-- The polar defect has trace `∑ (1 - √dₖ)²`. -/
theorem polar_defect_trace (hd : ∀ k, 0 < S.d k) :
    trace ((polar S - 1)ᵀ * G * (polar S - 1)) = ∑ k, (1 - Real.sqrt (S.d k)) ^ 2 := by
  rw [polar_sub_one, sandwich, trace_conj, trace_diagonal]
  exact Finset.sum_congr rfl fun k _ => defect_scalar (hd k)

omit [DecidableEq n] in
theorem sqrt_defect_le {x : ℝ} (hx : 0 ≤ x) : (1 - Real.sqrt x) ^ 2 ≤ (1 - x) ^ 2 := by
  have hs := Real.sqrt_nonneg x
  have hm : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx
  set r := Real.sqrt x
  rw [← hm]
  nlinarith [sq_nonneg (1 - Real.sqrt x), mul_nonneg hs (sq_nonneg (1 - Real.sqrt x))]

omit [DecidableEq n] in
/-- Sum of squares of nonnegative reals is at most the square of the sum. -/
theorem sum_sq_le_sq_sum (a : n → ℝ) (ha : ∀ k, 0 ≤ a k) :
    ∑ k, a k ^ 2 ≤ (∑ k, a k) ^ 2 := by
  have hk : ∀ k, a k ^ 2 ≤ a k * ∑ j, a j := fun k => by
    rw [sq]
    exact mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (fun j _ => ha j) (Finset.mem_univ k)) (ha k)
  calc ∑ k, a k ^ 2 ≤ ∑ k, a k * ∑ j, a j := Finset.sum_le_sum fun k _ => hk k
    _ = (∑ k, a k) ^ 2 := by rw [← Finset.sum_mul, sq]

end Diagonalization

section Alignment
variable {V : Type*} [AddCommGroup V] [Module ℝ V] {n : Type*} [Fintype n] [DecidableEq n]
variable (D M : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (E : n → V)

omit [DecidableEq n] in
theorem proj_combo (c : n → ℝ) (t : n → V) :
    proj M E (∑ i, c i • t i) = ∑ i, c i • proj M E (t i) := by
  simp only [proj, map_sum, map_smul, smul_eq_mul]
  simp_rw [Finset.sum_smul, Finset.smul_sum, smul_smul]
  exact Finset.sum_comm

omit [DecidableEq n] in
/-- A form vanishing on (E j, rem y) vanishes on (combination of projections, rem y). -/
theorem combo_rem (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (hB : ∀ i w, B (E i) (rem M E w) = 0)
    (t : n → V) (A : Matrix n n ℝ) (i : n) (y : V) :
    B (combo (fun j => proj M E (t j)) A i) (rem M E y) = 0 := by
  simp only [combo, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
    form_proj_rem M E B hB, smul_eq_mul, mul_zero, Finset.sum_const_zero]

omit [DecidableEq n] in
theorem D_combo (Λ : ℝ) (heig : ∀ i w, D (E i) w = Λ * M (E i) w)
    (t : n → V) (A : Matrix n n ℝ) (i : n) (x : V) :
    D (combo (fun j => proj M E (t j)) A i) x =
      Λ * M (combo (fun j => proj M E (t j)) A i) x := by
  simp only [combo, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
    smul_eq_mul, Finset.mul_sum, form_proj_left]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  rw [heig]
  ring

theorem gram_split (hON : ∀ i j, M (E i) (E j) = if i = j then 1 else 0)
    (hMs : ∀ x y, M x y = M y x) (trial : n → V)
    (htON : ∀ i j, M (trial i) (trial j) = if i = j then 1 else 0) :
    gramM M (fun j => proj M E (trial j)) = 1 - gramM M (fun j => rem M E (trial j)) := by
  ext i j
  have hR : ∀ a b, M (proj M E (trial a)) (rem M E (trial b)) = 0 := fun a b =>
    form_proj_rem M E M (fun k w => M_E_rem M E hON hMs k w) _ _
  have ht : M (trial i) (trial j) =
      M (proj M E (trial i)) (proj M E (trial j)) + M (rem M E (trial i)) (rem M E (trial j)) := by
    conv_lhs => rw [← proj_add_rem M E (trial i), ← proj_add_rem M E (trial j)]
    simp only [map_add, LinearMap.add_apply, hR, hMs (rem M E (trial i)) (proj M E (trial j))]
    ring
  rw [htON] at ht
  simpa only [gramM, Matrix.of_apply, Matrix.sub_apply, Matrix.one_apply] using
    (eq_sub_of_add_eq ht.symm)

/-- Polar (Löwdin) alignment of the projected trial frame. -/
theorem polar_alignment
    (hON : ∀ i j, M (E i) (E j) = if i = j then 1 else 0)
    (hDs : ∀ x y, D x y = D y x) (hMs : ∀ x y, M x y = M y x) (hMpos : ∀ x, 0 ≤ M x x)
    (Λ : ℝ) (hΛ : 0 ≤ Λ) (heig : ∀ i w, D (E i) w = Λ * M (E i) w)
    (one : V) (hone : ∀ i, M one (E i) = 0)
    (trial : n → V) (htON : ∀ i j, M (trial i) (trial j) = if i = j then 1 else 0)
    (hs1 : ∑ i, M (rem M E (trial i)) (rem M E (trial i)) < 1) :
    ∃ C : Matrix n n ℝ, Cᵀ = C ∧
      Cᵀ * gramM M (fun j => proj M E (trial j)) * C = 1 ∧
      (∀ i k, M (combo (fun j => proj M E (trial j)) C i)
        (combo (fun j => proj M E (trial j)) C k) = if i = k then 1 else 0) ∧
      (∀ i x, D (combo (fun j => proj M E (trial j)) C i) x =
        Λ * M (combo (fun j => proj M E (trial j)) C i) x) ∧
      (∀ i, M one (combo (fun j => proj M E (trial j)) C i) = 0) ∧
      (∀ i, proj M E (combo (fun j => proj M E (trial j)) C i) =
        combo (fun j => proj M E (trial j)) C i) ∧
      ∑ i, M (combo (fun j => proj M E (trial j)) C i - trial i)
          (combo (fun j => proj M E (trial j)) C i - trial i) ≤
        ∑ i, M (rem M E (trial i)) (rem M E (trial i)) +
          (∑ i, M (rem M E (trial i)) (rem M E (trial i))) ^ 2 ∧
      ∑ i, D (combo (fun j => proj M E (trial j)) C i - trial i)
          (combo (fun j => proj M E (trial j)) C i - trial i) ≤
        ∑ i, D (rem M E (trial i)) (rem M E (trial i)) +
          Λ * (∑ i, M (rem M E (trial i)) (rem M E (trial i))) ^ 2 := by
  set w : n → V := fun j => proj M E (trial j) with hw
  set v : n → V := fun j => rem M E (trial j) with hv
  set s := ∑ i, M (v i) (v i) with hs
  set Gm := gramM M w with hGm
  have hGsym : Gm.IsHermitian := by
    rw [isHermitian_iff_isSymm]
    ext i j
    simp [Gm, gramM, hMs]
  let S := diagOf hGsym
  have hsplit := gram_split M E hON hMs trial htON
  -- eigenvalues: d k = 1 - M (z k) (z k), z = combo v O
  have hdk : ∀ k, S.d k = 1 - M (combo v S.O k) (combo v S.O k) := by
    intro k
    have h1 := rotate S
    have h2 : S.Oᵀ * Gm * S.O = 1 - gramM M (combo v S.O) := by
      have hG' : Gm = 1 - gramM M v := hsplit
      rw [congrArg (fun X => S.Oᵀ * X * S.O) hG', gram_combo, Matrix.mul_sub, Matrix.sub_mul,
        Matrix.mul_one, S.left]
    have h3 := congrFun (congrFun (h1.symm.trans h2) k) k
    simpa [Matrix.sub_apply, Matrix.one_apply, gramM] using h3
  have hz : ∀ k, M (combo v S.O k) (combo v S.O k) ≤ s := by
    intro k
    have h := combo_le M hMs hMpos v (fun j => S.O j k)
    have hc : ∑ j, S.O j k ^ 2 = 1 := by
      have h1 := congrArg (fun X : Matrix n n ℝ => X k k) S.left
      simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, sq] using h1
    simpa [combo, hc] using h
  have hd : ∀ k, 0 < S.d k := fun k => by
    rw [hdk]; linarith [hz k]
  have hd1 : ∀ k, 0 ≤ 1 - S.d k := fun k => by
    rw [hdk]; linarith [hMpos (combo v S.O k)]
  have hsum_d : ∑ k, (1 - S.d k) = s := by
    have h1 : ∑ k, (1 - S.d k) = trace (gramM M (combo v S.O)) := by
      rw [trace_gramM]
      exact Finset.sum_congr rfl fun k _ => by rw [hdk]; ring
    rw [h1, gram_combo, trace_mul_cycle, S.right, Matrix.one_mul, trace_gramM]
  set C := polar S with hC
  have hCt : Cᵀ = C := polar_transpose S
  have hcong : Cᵀ * Gm * C = 1 := polar_congruence S hd
  set Φ := combo w C with hΦ
  -- orthonormality
  have hΦON : ∀ i k, M (Φ i) (Φ k) = if i = k then 1 else 0 := by
    intro i k
    have h := congrArg (fun X : Matrix n n ℝ => X i k) (gram_combo M w C)
    rw [hcong] at h
    simpa only [hΦ, gramM, Matrix.of_apply, Matrix.one_apply] using h
  have hΦeig : ∀ i x, D (Φ i) x = Λ * M (Φ i) x := fun i x =>
    D_combo D M E Λ heig trial C i x
  have hΦone : ∀ i, M one (Φ i) = 0 := by
    intro i
    rw [hMs, hΦ, combo]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      w, form_proj_left]
    simp [hMs (E _) one, hone]
  have hΦproj : ∀ i, proj M E (Φ i) = Φ i := by
    intro i
    rw [hΦ, combo, proj_combo]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    simp only [w, proj]
    refine Finset.sum_congr rfl fun l _ => ?_
    congr 1
    exact M_E_proj M E hON hMs l (trial j)
  -- defect a i = Φ i - w i
  have ha : ∀ i, Φ i - trial i = combo w (C - 1) i - v i := by
    intro i
    show combo w C i - trial i = combo w (C - 1) i - v i
    rw [combo_sub, combo_one, sub_sub]
    rw [show w i + v i = trial i from proj_add_rem M E (trial i)]
  have hatr : ∑ i, M (combo w (C - 1) i) (combo w (C - 1) i) ≤ s ^ 2 := by
    have h1 : ∑ i, M (combo w (C - 1) i) (combo w (C - 1) i) =
        ∑ k, (1 - Real.sqrt (S.d k)) ^ 2 := by
      rw [← trace_gramM, gram_combo, hC, polar_defect_trace S hd]
    rw [h1, ← hsum_d]
    calc ∑ k, (1 - Real.sqrt (S.d k)) ^ 2 ≤ ∑ k, (1 - S.d k) ^ 2 :=
          Finset.sum_le_sum fun k _ => sqrt_defect_le (hd k).le
      _ ≤ (∑ k, (1 - S.d k)) ^ 2 := sum_sq_le_sq_sum _ hd1
  have hMav : ∀ i, M (combo w (C - 1) i) (v i) = 0 := fun i =>
    combo_rem M E M (fun k x => M_E_rem M E hON hMs k x) trial (C - 1) i (trial i)
  have hDav : ∀ i, D (combo w (C - 1) i) (v i) = 0 := fun i =>
    combo_rem M E D (fun k x => D_E_rem D M E hON hMs Λ heig k x) trial (C - 1) i (trial i)
  have hDaa : ∀ i, D (combo w (C - 1) i) (combo w (C - 1) i) =
      Λ * M (combo w (C - 1) i) (combo w (C - 1) i) := fun i =>
    D_combo D M E Λ heig trial (C - 1) i _
  refine ⟨C, hCt, hcong, hΦON, hΦeig, hΦone, hΦproj, ?_, ?_⟩
  · have hexp : ∀ i, M (Φ i - trial i) (Φ i - trial i) =
        M (combo w (C - 1) i) (combo w (C - 1) i) + M (v i) (v i) := by
      intro i
      rw [ha i]
      simp only [map_sub, LinearMap.sub_apply, hMav, hMs (v i) (combo w (C - 1) i)]
      ring
    show ∑ i, M (Φ i - trial i) (Φ i - trial i) ≤ s + s ^ 2
    simp only [hexp, Finset.sum_add_distrib]
    linarith
  · have hexp : ∀ i, D (Φ i - trial i) (Φ i - trial i) =
        Λ * M (combo w (C - 1) i) (combo w (C - 1) i) + D (v i) (v i) := by
      intro i
      rw [ha i]
      simp only [map_sub, LinearMap.sub_apply, hDav, hDs (v i) (combo w (C - 1) i), hDaa]
      ring
    show ∑ i, D (Φ i - trial i) (Φ i - trial i) ≤ ∑ i, D (v i) (v i) + Λ * s ^ 2
    simp only [hexp, Finset.sum_add_distrib, ← Finset.mul_sum]
    have := mul_le_mul_of_nonneg_left hatr hΛ
    linarith

end Alignment

section Example

/-- Nonvacuous diagonalization: the identity Gram matrix gives `polar = 1`. -/
theorem polar_one_example :
    (polar (diagOf (Matrix.isHermitian_one : (1 : Matrix (Fin 3) (Fin 3) ℝ).IsHermitian)))ᵀ *
      (1 : Matrix (Fin 3) (Fin 3) ℝ) *
      polar (diagOf (Matrix.isHermitian_one : (1 : Matrix (Fin 3) (Fin 3) ℝ).IsHermitian)) = 1 := by
  apply polar_congruence
  intro k
  have h := rotate (diagOf (Matrix.isHermitian_one : (1 : Matrix (Fin 3) (Fin 3) ℝ).IsHermitian))
  have h2 := congrFun (congrFun h k) k
  rw [Matrix.mul_one, (diagOf _).left] at h2
  simp only [one_apply_eq, diagonal_apply_eq] at h2
  rw [← h2]
  norm_num

end Example

end Bolza.FormPolarAlignment
