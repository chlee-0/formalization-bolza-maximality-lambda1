/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.SpectralRate
public import Bolza.TestForms
public import Mathlib.Tactic.FinCases

@[expose] public section
noncomputable section
namespace Bolza.Octahedral

abbrev Triple := Fin 3 → ℝ
abbrev Mat := Matrix (Fin 3) (Fin 3) ℝ

/-- Eigenfunction order is [Z,X,Y]. These are the two half turns and the
three-cycle in the source's coordinate frame. Surface realization is separate. -/
def turnX : Mat := !![-1, 0, 0; 0, 1, 0; 0, 0, -1]
def turnZ : Mat := !![1, 0, 0; 0, -1, 0; 0, 0, -1]
def cycle : Mat := !![0, 0, 1; 1, 0, 0; 0, 1, 0]
def charX : Triple := ![1, -1, -1]
def charZ : Triple := ![-1, -1, 1]
def axis (k : Fin 3) : Triple := Pi.single k 1
def sourceCycle : Mat := !![0, 0, -1; 1, 0, 0; 0, -1, 0]

/-- An invariant coordinate Gram matrix is scalar. Positivity and its numerical
scale must come from the actual WP product, not from this algebraic statement. -/
theorem invariant_gram (W : Mat)
    (hx : Matrix.diagonal charX * W * Matrix.diagonal charX = W)
    (hz : Matrix.diagonal charZ * W * Matrix.diagonal charZ = W)
    (hc : sourceCycle * W * sourceCycle.transpose = W) :
    W = W 0 0 • (1 : Mat) := by
  have h10 : W 1 1 = W 0 0 := by
    have h := congrFun (congrFun hc 1) 1
    simpa [sourceCycle, Matrix.mul_apply, Matrix.vecMul, dotProduct, Matrix.transpose_apply, Fin.sum_univ_succ]
      using h.symm
  have h20 : W 2 2 = W 0 0 := by
    have h := congrFun (congrFun hc 0) 0
    simpa [sourceCycle, Matrix.mul_apply, Matrix.vecMul, dotProduct, Matrix.transpose_apply, Fin.sum_univ_succ] using h
  ext i j
  have hX := congrFun (congrFun hx i) j
  have hZ := congrFun (congrFun hz i) j
  fin_cases i <;> fin_cases j <;>
    norm_num [charX, charZ, Matrix.mul_apply, Matrix.vecMul, dotProduct, Matrix.diagonal_apply,
      Matrix.one_apply, Fin.sum_univ_succ] at hX hZ ⊢ <;> linarith

theorem invariant_gram_value (W : Mat)
    (hx : Matrix.diagonal charX * W * Matrix.diagonal charX = W)
    (hz : Matrix.diagonal charZ * W * Matrix.diagonal charZ = W)
    (hc : sourceCycle * W * sourceCycle.transpose = W) (u : Triple) :
    dotProduct u (W.mulVec u) = W 0 0 * (∑ k, u k ^ 2) := by
  conv_lhs => rw [invariant_gram W hx hz hc]
  simp [Matrix.mulVec, dotProduct, Matrix.one_apply, Fin.sum_univ_succ]
  <;> ring

/-- Source pairing v1↔ZY, v2↔ZX, v3↔XY. A choice of signed cyclic frame gives
the minus sign in the third entry; changing that frame preserves the moments. -/
def splitting (β : ℝ) (u : Triple) : Mat :=
  !![0, β * u 1, β * u 0;
     β * u 1, 0, -(β * u 2);
     β * u 0, -(β * u 2), 0]

theorem splitting_isHermitian (β : ℝ) (u : Triple) : (splitting β u).IsHermitian := by
  rw [Matrix.isHermitian_iff_isSymm]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [splitting, Matrix.transpose_apply]

theorem splitting_trace (β : ℝ) (u : Triple) : (splitting β u).trace = 0 := by
  simp [splitting, Matrix.trace, Fin.sum_univ_succ]

theorem splitting_moment (β : ℝ) (u : Triple) :
    (splitting β u * splitting β u).trace = 2 * β ^ 2 * (∑ k, u k ^ 2) := by
  simp [splitting, Matrix.trace, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_succ]
  <;> ring

/-- Two Klein-four characters determine the support. The cyclic action then
forces a single scalar. No irreducibility or Schur conclusion is assumed. -/
theorem basis_classification (T : Fin 3 → Mat)
    (hs : ∀ k, (T k).IsHermitian)
    (hx : ∀ k, turnX * T k * turnX = charX k • T k)
    (hz : ∀ k, turnZ * T k * turnZ = charZ k • T k)
    (hc0 : cycle.transpose * T 0 * cycle = -T 2)
    (hc1 : cycle.transpose * T 1 * cycle = T 0) :
    ∀ k, T k = splitting (T 0 0 2) (axis k) := by
  have h10 : T 1 0 1 = T 0 0 2 := by
    have h := congrFun (congrFun hc1 0) 2
    have hS := congrFun (congrFun (Matrix.isHermitian_iff_isSymm.mp (hs 1)) 0) 1
    simp [cycle, Matrix.mul_apply, Matrix.vecMul, dotProduct, Matrix.transpose_apply, Fin.sum_univ_succ] at h
    change T 1 1 0 = T 1 0 1 at hS
    linarith
  have h20 : T 2 1 2 = -(T 0 0 2) := by
    have h := congrFun (congrFun hc0 1) 2
    simp [cycle, Matrix.mul_apply, Matrix.vecMul, dotProduct, Matrix.transpose_apply, Fin.sum_univ_succ] at h
    have hS := congrFun (congrFun (Matrix.isHermitian_iff_isSymm.mp (hs 0)) 0) 2
    change T 0 2 0 = T 0 0 2 at hS
    linarith
  intro k
  ext i j
  have hX := congrFun (congrFun (hx k) i) j
  have hZ := congrFun (congrFun (hz k) i) j
  have hS : T k j i = T k i j := by
    exact congrFun (congrFun ((Matrix.isHermitian_iff_isSymm.mp (hs k))) i) j
  fin_cases k <;> fin_cases i <;> fin_cases j <;>
    norm_num [turnX, turnZ, charX, charZ, splitting, axis, Pi.single_apply,
      Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_succ] at hX hZ hS ⊢ <;> linarith

/-- Linearity supplies the value on every splitting direction from its basis
images; the coefficient β here is per unit coordinate, not yet per unit WP. -/
theorem linear_classification (B : Triple →ₗ[ℝ] Mat)
    (hs : ∀ k, (B (axis k)).IsHermitian)
    (hx : ∀ k, turnX * B (axis k) * turnX = charX k • B (axis k))
    (hz : ∀ k, turnZ * B (axis k) * turnZ = charZ k • B (axis k))
    (hc0 : cycle.transpose * B (axis 0) * cycle = -B (axis 2))
    (hc1 : cycle.transpose * B (axis 1) * cycle = B (axis 0)) (u : Triple) :
    B u = splitting (B (axis 0) 0 2) u := by
  have h := basis_classification (fun k => B (axis k)) hs hx hz hc0 hc1
  have hu : u = u 0 • axis 0 + u 1 • axis 1 + u 2 • axis 2 := by
    ext i
    fin_cases i <;> simp [axis, Pi.single_apply]
  conv_lhs => rw [hu, map_add, map_add, map_smul, map_smul, map_smul, h 0, h 1, h 2]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [splitting, axis, Pi.single_apply] <;> ring

theorem splitting_rate (β Y : ℝ) (u : Triple) (hn : ∑ k, u k ^ 2 = Y ^ 2) :
    ∃ i, (splitting_isHermitian β u).eigenvalues i ≤ -((|β| / Real.sqrt 3) * Y) := by
  apply Bolza.SpectralWitness.eigenvalue_le_beta _ β Y (splitting_trace β u)
  rw [splitting_moment, hn]

theorem splitting_unit_witness (β Y : ℝ) (u : Triple) (hn : ∑ k, u k ^ 2 = Y ^ 2) :
    ∃ e : EuclideanSpace ℝ (Fin 3), ‖e‖ = 1 ∧
      Bolza.SpectralWitness.quadratic (splitting β u) e ≤ -((|β| / Real.sqrt 3) * Y) :=
  Bolza.SpectralWitness.unit_witness (splitting_isHermitian β u) _
    (splitting_rate β Y u hn)

/-- Raw source directions have common WP norm σ. The same matrix then has
coefficient b/σ in WP coordinates σu. No sphere-to-surface factor is suppressed. -/
theorem splitting_rescale (b σ : ℝ) (hσ : 0 < σ) (u : Triple) :
    splitting b u = splitting (b / σ) (σ • u) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [splitting] <;> field_simp [ne_of_gt hσ] <;> ring

theorem wp_moment (b σ Y : ℝ) (hσ : 0 < σ) (u : Triple)
    (hn : σ ^ 2 * (∑ k, u k ^ 2) = Y ^ 2) :
    (splitting b u * splitting b u).trace = 2 * (b / σ) ^ 2 * Y ^ 2 := by
  rw [splitting_moment, ← hn]
  field_simp [ne_of_gt hσ]
  <;> ring

theorem wp_rate (b σ Y : ℝ) (hσ : 0 < σ) (u : Triple)
    (hn : σ ^ 2 * (∑ k, u k ^ 2) = Y ^ 2) :
    ∃ i, (splitting_isHermitian b u).eigenvalues i ≤
      -((|b / σ| / Real.sqrt 3) * Y) := by
  apply Bolza.SpectralWitness.eigenvalue_le_beta _ (b / σ) Y (splitting_trace b u)
  rw [wp_moment b σ Y hσ u hn]

theorem wp_rate_of_invariant_gram (W : Mat)
    (hx : Matrix.diagonal charX * W * Matrix.diagonal charX = W)
    (hz : Matrix.diagonal charZ * W * Matrix.diagonal charZ = W)
    (hc : sourceCycle * W * sourceCycle.transpose = W)
    (b σ Y : ℝ) (hσ : 0 < σ) (hscale : W 0 0 = σ ^ 2) (u : Triple)
    (hnorm : dotProduct u (W.mulVec u) = Y ^ 2) :
    ∃ i, (splitting_isHermitian b u).eigenvalues i ≤ -((|b / σ| / Real.sqrt 3) * Y) := by
  apply wp_rate b σ Y hσ u
  rwa [invariant_gram_value W hx hz hc u, hscale] at hnorm

/-- Six ordered off-diagonal entries, with coefficient signs of magnitude ≤1. -/
def contraction (b : ℝ) (s : Triple) : ℝ :=
  2 * (s 0 * splitting b (axis 0) 0 2 + s 1 * splitting b (axis 1) 0 1 +
    s 2 * splitting b (axis 2) 1 2)

theorem contraction_le (b : ℝ) (s : Triple) (hs : ∀ k, |s k| ≤ 1) :
    |contraction b s| ≤ 6 * |b| := by
  have hb (k : Fin 3) : |s k * b| ≤ |b| := by
    rw [abs_mul]
    simpa using mul_le_mul_of_nonneg_right (hs k) (abs_nonneg b)
  have h := abs_add_le (s 0 * b + s 1 * b) (-(s 2 * b))
  have h' := abs_add_le (s 0 * b) (s 1 * b)
  simp only [abs_neg] at h
  have he : contraction b s = 2 * (s 0 * b + s 1 * b + -(s 2 * b)) := by
    simp [contraction, splitting, axis, Pi.single_apply]
  rw [he, abs_mul, abs_of_pos (show (0 : ℝ) < 2 by norm_num)]
  nlinarith only [h, h', hb 0, hb 1, hb 2]

/-- Projected, unnormalized reference vectors multiply the true contraction by
p=1-ε. Dropping this factor is conservative when 0≤p≤1. -/
theorem projected_contraction_le (b p : ℝ) (s : Triple)
    (hp : 0 ≤ p) (hp1 : p ≤ 1) (hs : ∀ k, |s k| ≤ 1) :
    |p * contraction b s| ≤ 6 * |b| := by
  rw [abs_mul, abs_of_nonneg hp]
  calc
    _ ≤ 1 * |contraction b s| := mul_le_mul_of_nonneg_right hp1 (abs_nonneg _)
    _ ≤ _ := by simpa using contraction_le b s hs

/-- A certified contraction error yields a
lower bound on the coefficient per unit surface WP norm. No numbers are assumed. -/
theorem beta_lower (b σ C Chat err lower : ℝ) (hσ : 0 < σ)
    (herror : |Chat - C| ≤ err) (hcontract : |C| ≤ 6 * |b|)
    (hlower : lower ≤ |Chat| - err) :
    lower / (6 * σ) ≤ |b / σ| := by
  have htriangle : |Chat| ≤ |Chat - C| + |C| := by
    simpa using abs_add_le (Chat - C) C
  rw [abs_div, abs_of_pos hσ]
  apply (div_le_div_iff₀ (by positivity : 0 < 6 * σ) hσ).2
  have hl : lower ≤ 6 * |b| := by linarith
  nlinarith only [mul_le_mul_of_nonneg_right hl (le_of_lt hσ)]

theorem beta_lower_from_projected (b σ p Chat err lower : ℝ) (hσ : 0 < σ)
    (s : Triple) (hs : ∀ k, |s k| ≤ 1) (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (herror : |Chat - p * contraction b s| ≤ err)
    (hlower : lower ≤ |Chat| - err) : lower / (6 * σ) ≤ |b / σ| :=
  beta_lower b σ _ Chat err lower hσ herror (projected_contraction_le b p s hp hp1 hs) hlower

/-- A generator-equivariant linear splitting pencil supplies the two moments
directly, with the original common-norm scale retained in the rate. -/
theorem rate_of_generators (B : Triple →ₗ[ℝ] Mat)
    (hs : ∀ k, (B (axis k)).IsHermitian)
    (hx : ∀ k, turnX * B (axis k) * turnX = charX k • B (axis k))
    (hz : ∀ k, turnZ * B (axis k) * turnZ = charZ k • B (axis k))
    (hc0 : cycle.transpose * B (axis 0) * cycle = -B (axis 2))
    (hc1 : cycle.transpose * B (axis 1) * cycle = B (axis 0))
    (σ Y : ℝ) (hσ : 0 < σ) (u : Triple)
    (hn : σ ^ 2 * (∑ k, u k ^ 2) = Y ^ 2) (hBu : (B u).IsHermitian) :
    ∃ i, hBu.eigenvalues i ≤ -((|B (axis 0) 0 2 / σ| / Real.sqrt 3) * Y) := by
  have he := linear_classification B hs hx hz hc0 hc1 u
  apply Bolza.SpectralWitness.eigenvalue_le_beta hBu _ Y
  · rw [he, splitting_trace]
  · rw [he, wp_moment _ σ Y hσ u hn]

/-- The normalized splitting rate feeds the existing actual-form cone witness.
The equality identifies the pulled-back first variation, not a surface theorem. -/
theorem cone_deficit_wp {U V : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [AddCommGroup V] [Module ℝ V] (e : OrthonormalBasis (Fin 3) ℝ U) (T : U →ₗ[ℝ] V)
    (K G L H₂ H₃ H₄ : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (Λ b σ Y c₂ c₃ c₄ : ℝ)
    (hσ : 0 < σ) (u : Triple) (hn : σ ^ 2 * (∑ k, u k ^ 2) = Y ^ 2)
    (hL : ∀ v w, L v w = L w v)
    (hmatrix : Bolza.TestForms.matrix e T L = splitting b u)
    (hdecomp : (K - Λ • G).compl₁₂ T T = (L + H₂ + H₃ + H₄).compl₁₂ T T)
    (h₂ : ∀ v, ‖v‖ = 1 → H₂ (T v) (T v) ≤ c₂)
    (h₃ : ∀ v, ‖v‖ = 1 → H₃ (T v) (T v) ≤ c₃)
    (h₄ : ∀ v, ‖v‖ = 1 → H₄ (T v) (T v) ≤ c₄) :
    ∃ v : U, ‖v‖ = 1 ∧ K (T v) (T v) - Λ * G (T v) (T v) ≤
      -((|b / σ| / Real.sqrt 3) * Y) + c₂ + c₃ + c₄ := by
  apply Bolza.TestForms.cone_form_deficit e T K G L H₂ H₃ H₄ Λ _ c₂ c₃ c₄ hL
    ?_ hdecomp h₂ h₃ h₄
  apply Bolza.SpectralWitness.eigenvalue_le_beta _ (b / σ) Y
  · rw [hmatrix, splitting_trace]
  · rw [hmatrix, wp_moment b σ Y hσ u hn]

/-- A nonzero source-coordinate model has the stated generator action. -/
theorem splitting_generators (β : ℝ) :
    (∀ k, turnX * splitting β (axis k) * turnX = charX k • splitting β (axis k)) ∧
    (∀ k, turnZ * splitting β (axis k) * turnZ = charZ k • splitting β (axis k)) ∧
    cycle.transpose * splitting β (axis 0) * cycle = -splitting β (axis 2) ∧
    cycle.transpose * splitting β (axis 1) * cycle = splitting β (axis 0) := by
  constructor
  · intro k; ext i j
    fin_cases k <;> fin_cases i <;> fin_cases j <;>
      simp [turnX, splitting, axis, charX, Pi.single_apply, Matrix.mul_apply, Matrix.vecMul, dotProduct,
        Fin.sum_univ_succ]
  constructor
  · intro k; ext i j
    fin_cases k <;> fin_cases i <;> fin_cases j <;>
      simp [turnZ, splitting, axis, charZ, Pi.single_apply, Matrix.mul_apply, Matrix.vecMul, dotProduct,
        Fin.sum_univ_succ]
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [cycle, splitting, axis, Pi.single_apply, Matrix.mul_apply, Matrix.vecMul, dotProduct,
      Matrix.transpose_apply, Fin.sum_univ_succ]

theorem axis_moment_nonzero :
    (splitting 1 (axis 0) * splitting 1 (axis 0)).trace = 2 := by
  rw [splitting_moment]
  norm_num [axis, Pi.single_apply, Fin.sum_univ_succ]

/-- Nontrivial rescaling: raw b=2, common WP norm=2, direction norm=2. -/
theorem wp_axis_model :
    (splitting 2 (axis 0) * splitting 2 (axis 0)).trace =
      2 * ((2 : ℝ) / 2) ^ 2 * 2 ^ 2 := by
  apply wp_moment 2 2 2 (by norm_num) (axis 0)
  norm_num [axis, Pi.single_apply, Fin.sum_univ_succ]

/-- A nonzero projected contraction gives 3/4≤|β|=1, testing the conservative
factor p=3/4 and the common WP scale σ=2 together. -/
theorem projected_beta_model : (3 : ℝ) / 4 ≤ |(2 : ℝ) / 2| := by
  have h := beta_lower_from_projected 2 2 (3 / 4) 9 0 9 (by norm_num)
    (![1, 1, -1] : Triple) (by intro k; fin_cases k <;> norm_num)
    (by norm_num) (by norm_num)
    (by norm_num [contraction, splitting, axis, Pi.single_apply]) (by norm_num)
  convert h using 1 <;> norm_num

end Bolza.Octahedral
