/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.ConePatternBounds
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The mixed and pure cubic pattern bounds for the cone in the Bolza ball theorem. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped BigOperators

namespace Bolza.ConeCubicBounds

open ConePatternBounds

def cyclicPairs (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![x 1 * x 2, x 2 * x 0, x 0 * x 1]

def mixedProducts (x y : Fin 3 → ℝ) (i : Fin 3) : ℝ :=
  cyclicPairs x i * y i

def diagonal (d h : ℝ) (x y : Fin 3 → ℝ) (i : Fin 3) : ℝ :=
  h * (∑ j, mixedProducts x y j) + (d - h) * mixedProducts x y i

def offDiagonal (a b c : ℝ) (x y : Fin 3 → ℝ) (i : Fin 3) : ℝ :=
  b * sqNorm x * y i + (a - b - c) * x i ^ 2 * y i + c * x i * dot x y

def fromEntries (g f : Fin 3 → ℝ) : Fin 3 → Fin 3 → ℝ :=
  ![![g 2, f 1, f 0], ![f 1, g 0, -f 2], ![f 0, -f 2, g 1]]

/-- The symmetric cubic pattern, quadratic in `x` and linear in `y`. -/
def cubicMatrix (a b c d h : ℝ) (x y : Fin 3 → ℝ) : Fin 3 → Fin 3 → ℝ :=
  fromEntries (diagonal d h x y) (offDiagonal a b c x y)

private theorem sqNorm_nonneg (x : Fin 3 → ℝ) : 0 ≤ sqNorm x :=
  Finset.sum_nonneg fun i _ => sq_nonneg (x i)

private theorem coord_sq_le (x : Fin 3 → ℝ) (i : Fin 3) : x i ^ 2 ≤ sqNorm x :=
  Finset.single_le_sum (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i)

private theorem dot_abs_le (x y : Fin 3 → ℝ) :
    |dot x y| ≤ √(sqNorm x) * √(sqNorm y) := by
  rw [← Real.sqrt_mul (sqNorm_nonneg x)]
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs]
  exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _

private theorem pairs_norm (x : Fin 3 → ℝ) :
    √(sqNorm (cyclicPairs x)) ≤ sqNorm x / √3 := by
  have hp : 3 * sqNorm (cyclicPairs x) ≤ sqNorm x ^ 2 := by
    simp [sqNorm, cyclicPairs, Fin.sum_univ_three]
    nlinarith only [sq_nonneg (x 0 ^ 2 - x 1 ^ 2), sq_nonneg (x 1 ^ 2 - x 2 ^ 2),
      sq_nonneg (x 2 ^ 2 - x 0 ^ 2)]
  apply (sq_le_sq₀ (Real.sqrt_nonneg _) (div_nonneg (sqNorm_nonneg x) (Real.sqrt_nonneg _))).mp
  rw [Real.sq_sqrt (sqNorm_nonneg _), div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  linarith only [hp]

private def offWeights (e : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![e 0 * e 2, e 0 * e 1, -(e 1 * e 2)]

/-- A common bound for the quadratic form in terms of its diagonal and off-diagonal entries. -/
private theorem eval_bound (g f e : Fin 3 → ℝ) (G F : ℝ)
    (hg : ∀ i, |g i| ≤ G) (hf : √(sqNorm f) ≤ F) :
    |quadraticEval (fromEntries g f) e| ≤ (G + 2 * (F / √3)) * sqNorm e := by
  have hentry (i : Fin 3) (r : ℝ) : |g i * r ^ 2| ≤ G * r ^ 2 := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg r)]
    exact mul_le_mul_of_nonneg_right (hg i) (sq_nonneg r)
  have hdiag : |g 2 * e 0 ^ 2 + g 0 * e 1 ^ 2 + g 1 * e 2 ^ 2| ≤ G * sqNorm e := by
    calc
      _ ≤ (|g 2 * e 0 ^ 2| + |g 0 * e 1 ^ 2|) + |g 1 * e 2 ^ 2| :=
        (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ ≤ G * e 0 ^ 2 + G * e 1 ^ 2 + G * e 2 ^ 2 :=
        add_le_add (add_le_add (hentry 2 (e 0)) (hentry 0 (e 1))) (hentry 1 (e 2))
      _ = _ := by simp only [sqNorm, Fin.sum_univ_three]; ring
  have hweights : sqNorm (offWeights e) = sqNorm (cyclicPairs e) := by
    simp [sqNorm, offWeights, cyclicPairs, Fin.sum_univ_three]
    ring
  have hoff : |dot f (offWeights e)| ≤ F * (sqNorm e / √3) := by
    apply (dot_abs_le f (offWeights e)).trans
    rw [hweights]
    exact mul_le_mul hf (pairs_norm e) (Real.sqrt_nonneg _) ((Real.sqrt_nonneg _).trans hf)
  calc
    |quadraticEval (fromEntries g f) e| =
        |(g 2 * e 0 ^ 2 + g 0 * e 1 ^ 2 + g 1 * e 2 ^ 2) + 2 * dot f (offWeights e)| := by
      congr 1
      simp [quadraticEval, fromEntries, dot, offWeights, Fin.sum_univ_three]
      ring
    _ ≤ _ + |2 * dot f (offWeights e)| := abs_add_le _ _
    _ = _ + 2 * |dot f (offWeights e)| := by
      rw [abs_mul (2 : ℝ), abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    _ ≤ G * sqNorm e + 2 * (F * (sqNorm e / √3)) :=
      add_le_add hdiag (mul_le_mul_of_nonneg_left hoff (by norm_num))
    _ = _ := by ring

private theorem diagonal_unit_bound (d h : ℝ) (x y : Fin 3 → ℝ)
    (hx : sqNorm x = 1) (hy : sqNorm y = 1) (i : Fin 3) :
    |diagonal d h x y i| ≤ max |d| |h| / √3 := by
  have ht : (∑ j, |mixedProducts x y j|) ≤ 1 / √3 := by
    calc
      _ = dot (fun j => |cyclicPairs x j|) (fun j => |y j|) := by
        simp only [mixedProducts, dot, abs_mul]
      _ ≤ √(sqNorm (fun j => |cyclicPairs x j|)) * √(sqNorm (fun j => |y j|)) :=
        (le_abs_self _).trans (dot_abs_le _ _)
      _ = √(sqNorm (cyclicPairs x)) := by
        have hcyc : sqNorm (fun j => |cyclicPairs x j|) = sqNorm (cyclicPairs x) := by
          simp only [sqNorm, sq_abs]
        have hy' : sqNorm (fun j => |y j|) = 1 := by
          simpa only [sqNorm, sq_abs] using hy
        rw [hcyc, hy', Real.sqrt_one, mul_one]
      _ ≤ _ := by simpa only [hx] using pairs_norm x
  have hg : diagonal d h x y i =
      ∑ j : Fin 3, (if j = i then d else h) * mixedProducts x y j := by
    fin_cases i <;> simp [diagonal, Fin.sum_univ_three] <;> ring
  rw [hg]
  calc
    _ ≤ ∑ j : Fin 3, |(if j = i then d else h) * mixedProducts x y j| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j : Fin 3, max |d| |h| * |mixedProducts x y j| := by
      apply Finset.sum_le_sum
      intro j _
      rw [abs_mul]
      apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
      split_ifs
      · exact le_max_left _ _
      · exact le_max_right _ _
    _ = max |d| |h| * (∑ j, |mixedProducts x y j|) := by rw [Finset.mul_sum]
    _ ≤ max |d| |h| * (1 / √3) :=
      mul_le_mul_of_nonneg_left ht ((abs_nonneg d).trans (le_max_left _ _))
    _ = _ := by ring

/-- For unit `x`, the complements of the diagonal and rank-one maps contract.
Writing the off-diagonal vector as their weighted sum gives its norm bound. -/
private theorem offDiagonal_unit_bound (a b c : ℝ) (x y : Fin 3 → ℝ)
    (hx : sqNorm x = 1) (hy : sqNorm y = 1) (hc : 0 < c) (hab : 0 < a - b - c) (ha : a < 0) :
    √(sqNorm (offDiagonal a b c x y)) ≤ |b| := by
  let f := offDiagonal a b c x y
  let D : Fin 3 → ℝ := fun i => (1 - x i ^ 2) * y i
  let P : Fin 3 → ℝ := fun i => y i - dot x y * x i
  have hD : sqNorm D ≤ 1 := by
    rw [← hy]
    apply Finset.sum_le_sum
    intro i _
    change ((1 - x i ^ 2) * y i) ^ 2 ≤ y i ^ 2
    have hxi : x i ^ 2 ≤ 1 := (coord_sq_le x i).trans_eq hx
    have hcomp : (1 - x i ^ 2) ^ 2 ≤ (1 : ℝ) ^ 2 :=
      (sq_le_sq₀ (sub_nonneg.mpr hxi) zero_le_one).mpr (by linarith only [sq_nonneg (x i)])
    rw [mul_pow]
    simpa using mul_le_mul_of_nonneg_right hcomp (sq_nonneg (y i))
  have hP : sqNorm P ≤ 1 := by
    calc
      _ = sqNorm y - 2 * dot x y ^ 2 + dot x y ^ 2 * sqNorm x := by
        simp [P, sqNorm, dot, Fin.sum_univ_three]
        ring
      _ ≤ _ := by rw [hx, hy]; nlinarith only [sq_nonneg (dot x y)]
  have hvec : f = fun i => a * y i - (a - b - c) * D i - c * P i := by
    funext i
    dsimp [f, offDiagonal, D, P]
    rw [hx]
    ring
  have hdot : sqNorm f = a * dot y f - (a - b - c) * dot D f - c * dot P f := by
    calc
      _ = dot f f := by simp only [dot, sqNorm, pow_two]
      _ = dot (fun i => a * y i - (a - b - c) * D i - c * P i) f :=
        congrArg (fun v => dot v f) hvec
      _ = _ := by simp only [dot, Fin.sum_univ_three]; ring
  let R := √(sqNorm f)
  have hpair (v : Fin 3 → ℝ) (hv : sqNorm v ≤ 1) : -R ≤ dot v f := by
    have hv' : √(sqNorm v) ≤ 1 := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hv
    have h := mul_le_mul_of_nonneg_right hv' (Real.sqrt_nonneg (sqNorm f))
    exact (abs_le.mp ((dot_abs_le v f).trans (by simpa only [one_mul] using h))).1
  have hyf := mul_le_mul_of_nonpos_left (hpair y hy.le) ha.le
  have hDf := mul_le_mul_of_nonpos_left (hpair D hD) (neg_nonpos.mpr hab.le)
  have hPf := mul_le_mul_of_nonpos_left (hpair P hP) (neg_nonpos.mpr hc.le)
  have hb : b < 0 := by linarith only [ha, hab, hc]
  have hfR : sqNorm f ≤ |b| * R := by
    rw [abs_of_neg hb]
    nlinarith only [hdot, hyf, hDf, hPf]
  have hR : R ^ 2 = sqNorm f := Real.sq_sqrt (sqNorm_nonneg f)
  change R ≤ |b|
  by_contra! hbad
  have hpos : 0 < R := (abs_nonneg b).trans_lt hbad
  nlinarith only [hR, hfR, mul_pos (sub_pos.mpr hbad) hpos]

private theorem mixed_unit (a b c d h : ℝ) (x y e : Fin 3 → ℝ)
    (hx : sqNorm x = 1) (hy : sqNorm y = 1) (hc : 0 < c) (hab : 0 < a - b - c) (ha : a < 0) :
    |quadraticEval (cubicMatrix a b c d h x y) e| ≤
      (max |d| |h| + 2 * |b|) / √3 * sqNorm e := by
  calc
    _ ≤ (max |d| |h| / √3 + 2 * (|b| / √3)) * sqNorm e := by
      simpa only [cubicMatrix] using
        eval_bound _ _ e _ _ (diagonal_unit_bound d h x y hx hy)
          (offDiagonal_unit_bound a b c x y hx hy hc hab ha)
    _ = _ := by ring

private theorem cubic_eval_smul (a b c d h r s : ℝ) (x y e : Fin 3 → ℝ) :
    quadraticEval (cubicMatrix a b c d h (r • x) (s • y)) e =
      (r ^ 2 * s) * quadraticEval (cubicMatrix a b c d h x y) e := by
  simp [quadraticEval, cubicMatrix, fromEntries, diagonal, offDiagonal, mixedProducts, cyclicPairs,
    sqNorm, dot, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul]
  ring

private theorem unit_direction (x : Fin 3 → ℝ) :
    ∃ v : Fin 3 → ℝ, sqNorm v = 1 ∧ x = √(sqNorm x) • v := by
  by_cases hx : sqNorm x = 0
  · have hx0 : x = 0 := by
      funext i
      have h := (coord_sq_le x i).trans_eq hx
      have hz : x i ^ 2 = 0 := le_antisymm h (sq_nonneg _)
      simpa using hz
    refine ⟨![1, 0, 0], by norm_num [sqNorm, Fin.sum_univ_three], ?_⟩
    rw [hx, Real.sqrt_zero, zero_smul]
    exact hx0
  have hr : √(sqNorm x) ≠ 0 :=
    (Real.sqrt_pos.2 (lt_of_le_of_ne (sqNorm_nonneg x) (Ne.symm hx))).ne'
  refine ⟨(√(sqNorm x))⁻¹ • x, ?_, by rw [smul_smul, mul_inv_cancel₀ hr, one_smul]⟩
  have hscale (r : ℝ) : sqNorm (r • x) = r ^ 2 * sqNorm x := by
    simp only [sqNorm, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.mul_sum]
  calc
    _ = ((√(sqNorm x))⁻¹) ^ 2 * sqNorm x := hscale _
    _ = ((√(sqNorm x))⁻¹) ^ 2 * (√(sqNorm x)) ^ 2 :=
      congrArg (fun t => ((√(sqNorm x))⁻¹) ^ 2 * t) (Real.sq_sqrt (sqNorm_nonneg x)).symm
    _ = 1 := by rw [inv_pow, inv_mul_cancel₀ (pow_ne_zero _ hr)]

/-- The mixed cubic bound with the full direction and test-vector size factors. -/
theorem mixed_bound (a b c d h : ℝ) (x y e : Fin 3 → ℝ)
    (hc : 0 < c) (hab : 0 < a - b - c) (ha : a < 0) :
    |quadraticEval (cubicMatrix a b c d h x y) e| ≤
      (max |d| |h| + 2 * |b|) / √3 * sqNorm x * √(sqNorm y) * sqNorm e := by
  obtain ⟨v, hv, hx⟩ := unit_direction x
  obtain ⟨w, hw, hy⟩ := unit_direction y
  have heval : quadraticEval (cubicMatrix a b c d h x y) e =
      ((√(sqNorm x)) ^ 2 * √(sqNorm y)) * quadraticEval (cubicMatrix a b c d h v w) e :=
    (congrArg₂ (fun x y => quadraticEval (cubicMatrix a b c d h x y) e) hx hy).trans
      (cubic_eval_smul a b c d h _ _ v w e)
  rw [heval, abs_mul, abs_of_nonneg (mul_nonneg (sq_nonneg _) (Real.sqrt_nonneg _)),
    Real.sq_sqrt (sqNorm_nonneg x)]
  exact (mul_le_mul_of_nonneg_left (mixed_unit a b c d h v w e hv hw hc hab ha)
    (mul_nonneg (sqNorm_nonneg x) (Real.sqrt_nonneg _))).trans_eq (by ring)

private theorem amgm_three (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    27 * (a * b * c) ≤ (a + b + c) ^ 3 := by
  nlinarith only [mul_nonneg (add_nonneg (add_nonneg ha hb) hc)
      (add_nonneg (add_nonneg (sq_nonneg (a - b)) (sq_nonneg (b - c))) (sq_nonneg (c - a))),
    mul_nonneg ha (sq_nonneg (b - c)), mul_nonneg hb (sq_nonneg (c - a)),
    mul_nonneg hc (sq_nonneg (a - b))]

private theorem pure_product_unit (y : Fin 3 → ℝ) (hy : sqNorm y = 1) :
    |y 0 * y 1 * y 2| ≤ 1 / (3 * √3) := by
  have hy' : y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 = 1 := by
    simpa only [sqNorm, Fin.sum_univ_three] using hy
  have h : 27 * (y 0 * y 1 * y 2) ^ 2 ≤ 1 := by
    calc
      _ = 27 * (y 0 ^ 2 * y 1 ^ 2 * y 2 ^ 2) := by ring
      _ ≤ (y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2) ^ 3 :=
        amgm_three _ _ _ (sq_nonneg _) (sq_nonneg _) (sq_nonneg _)
      _ = _ := by rw [hy', one_pow]
  apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
  rw [sq_abs, div_pow, mul_pow (3 : ℝ), Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  linarith only [h]

/-- The tangent inequality at `1/3` gives Jensen's bound for the pure vector. -/
private theorem pure_off_unit (a b c : ℝ) (y : Fin 3 → ℝ) (hy : sqNorm y = 1)
    (hL : 0 < -a) (hLU : -a < -(b + c))
    (hconc : 3 * (-(b + c) - (-a)) < 2 * -(b + c)) :
    √(sqNorm (offDiagonal a b c y y)) ≤ -(b + c) - (-(b + c) - (-a)) / 3 := by
  let U := -(b + c)
  let L := -a
  let δ := U - L
  change √(sqNorm (offDiagonal a b c y y)) ≤ U - δ / 3
  have hδ : 0 ≤ δ := sub_nonneg.mpr hLU.le
  have hδU : 3 * δ < 2 * U := hconc
  have hupper : 0 ≤ U - δ / 3 := by
    change 0 ≤ -(b + c) - (-(b + c) - (-a)) / 3
    linarith only [hL, hLU]
  have hyy : dot y y = 1 := by simpa only [dot, sqNorm, pow_two] using hy
  have hoff (i : Fin 3) : offDiagonal a b c y y i = -(U - δ * y i ^ 2) * y i := by
    rw [offDiagonal, hy, hyy]
    dsimp [U, L, δ]
    ring
  let slope := U ^ 2 - 4 * U * δ / 3 + δ ^ 2 / 3
  have tangent (q : ℝ) (hq : q ≤ 1) :
      q * (U - δ * q) ^ 2 ≤ (1 / 3) * (U - δ / 3) ^ 2 + slope * (q - 1 / 3) := by
    have hb := mul_le_mul_of_nonneg_left (show q + 2 / 3 ≤ 3 by linarith only [hq]) hδ
    have hr : 0 ≤ 2 * U - δ * (q + 2 / 3) := by linarith only [hb, hδU]
    have hremainder := mul_nonneg (mul_nonneg hδ (sq_nonneg (q - 1 / 3))) hr
    dsimp [slope]
    nlinarith only [hremainder]
  have hy' : y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 = 1 := by
    simpa only [sqNorm, Fin.sum_univ_three] using hy
  have hlin : slope * (y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 - 1) = 0 := by rw [hy', sub_self, mul_zero]
  have hq (i : Fin 3) : y i ^ 2 ≤ 1 := (coord_sq_le y i).trans_eq hy
  apply (sq_le_sq₀ (Real.sqrt_nonneg _) hupper).mp
  rw [Real.sq_sqrt (sqNorm_nonneg _)]
  simp only [sqNorm, Fin.sum_univ_three, hoff]
  nlinarith only [tangent (y 0 ^ 2) (hq 0), tangent (y 1 ^ 2) (hq 1),
    tangent (y 2 ^ 2) (hq 2), hlin]

private theorem pure_unit (a b c d h : ℝ) (y e : Fin 3 → ℝ) (hy : sqNorm y = 1)
    (hL : 0 < -a) (hLU : -a < -(b + c))
    (hconc : 3 * (-(b + c) - (-a)) < 2 * -(b + c)) (hdh : 0 < d + 2 * h) :
    |quadraticEval (cubicMatrix a b c d h y y) e| ≤
      (d + 2 * h + 4 * (-(b + c)) + 2 * (-a)) / (3 * √3) * sqNorm e := by
  have hg (i : Fin 3) : |diagonal d h y y i| ≤ (d + 2 * h) / (3 * √3) := by
    have hdiag : diagonal d h y y i = (d + 2 * h) * (y 0 * y 1 * y 2) := by
      fin_cases i <;> simp [diagonal, mixedProducts, cyclicPairs, Fin.sum_univ_three] <;> ring
    rw [hdiag, abs_mul, abs_of_pos hdh]
    exact (mul_le_mul_of_nonneg_left (pure_product_unit y hy) hdh.le).trans_eq (by ring)
  calc
    _ ≤ ((d + 2 * h) / (3 * √3) + 2 * ((-(b + c) - (-(b + c) - (-a)) / 3) / √3)) * sqNorm e := by
      simpa only [cubicMatrix] using
        eval_bound _ _ e _ _ hg (pure_off_unit a b c y hy hL hLU hconc)
    _ = _ := by simp only [← div_div]; ring

/-- The pure cubic bound, with `U = -(b+c)` and `L = -a`. -/
theorem pure_bound (a b c d h : ℝ) (y e : Fin 3 → ℝ)
    (hL : 0 < -a) (hLU : -a < -(b + c))
    (hconc : 3 * (-(b + c) - (-a)) < 2 * -(b + c)) (hdh : 0 < d + 2 * h) :
    |quadraticEval (cubicMatrix a b c d h y y) e| ≤
      (d + 2 * h + 4 * (-(b + c)) + 2 * (-a)) / (3 * √3) * (√(sqNorm y)) ^ 3 * sqNorm e := by
  obtain ⟨w, hw, hy⟩ := unit_direction y
  have heval : quadraticEval (cubicMatrix a b c d h y y) e =
      ((√(sqNorm y)) ^ 2 * √(sqNorm y)) * quadraticEval (cubicMatrix a b c d h w w) e :=
    (congrArg (fun y => quadraticEval (cubicMatrix a b c d h y y) e) hy).trans
      (cubic_eval_smul a b c d h _ _ w w e)
  rw [heval, abs_mul, abs_of_nonneg (mul_nonneg (sq_nonneg _) (Real.sqrt_nonneg _))]
  exact (mul_le_mul_of_nonneg_left (pure_unit a b c d h w e hw hL hLU hconc hdh)
    (mul_nonneg (sq_nonneg _) (Real.sqrt_nonneg _))).trans_eq (by ring)

private theorem cubic_majorant (X Y : ℝ) (hX : 0 ≤ X) (hY : 0 ≤ Y) :
    (702 / 1000) * X * √Y + (231 / 1000) * (√Y) ^ 3 ≤ (331 / 1000) * (√(X + Y)) ^ 3 := by
  let r := √(X + Y)
  let y := √Y
  change (702 / 1000) * X * y + (231 / 1000) * y ^ 3 ≤ (331 / 1000) * r ^ 3
  have hr2 : r ^ 2 = X + Y := Real.sq_sqrt (add_nonneg hX hY)
  have hy2 : y ^ 2 = Y := Real.sq_sqrt hY
  by_cases hr : r = 0
  · have hsum : X + Y = 0 := by simpa only [hr, zero_pow (by decide : (2 : ℕ) ≠ 0)] using hr2.symm
    have hy0 : Y = 0 := by linarith only [hsum, hX, hY]
    have hy : y = 0 := by simp [y, hy0]
    simp [hr, hy]
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hrpos : 0 < r := lt_of_le_of_ne hr0 (Ne.symm hr)
  let s := y / r
  have hyr : y ≤ r := Real.sqrt_le_sqrt (by linarith only [hX])
  have hs0 : 0 ≤ s := div_nonneg (Real.sqrt_nonneg Y) hr0
  have hs1 : s ≤ 1 := (div_le_iff₀ hrpos).mpr (by simpa only [one_mul] using hyr)
  have hs : y = s * r := (div_mul_cancel₀ y hr).symm
  have hsplit : X = r ^ 2 - y ^ 2 := by linarith only [hr2, hy2]
  calc
    _ = r ^ 3 * ((702 / 1000) * s - (471 / 1000) * s ^ 3) := by rw [hsplit, hs]; ring
    _ ≤ r ^ 3 * (331 / 1000) := mul_le_mul_of_nonneg_left
      (ConePatternBounds.cubic_slope s hs0 hs1) (pow_nonneg hr0 3)
    _ = _ := by ring

/-- Combine the mixed and pure bounds with the numerical enclosure hypotheses. -/
theorem cone_cubic (a b c d h : ℝ) (x y e : Fin 3 → ℝ)
    (hc : 0 < c) (hab : 0 < a - b - c) (ha : a < 0)
    (hconc : 3 * (-(b + c) - (-a)) < 2 * -(b + c)) (hdh : 0 < d + 2 * h)
    (hm : (max |d| |h| + 2 * |b|) / √3 ≤ 702 / 1000)
    (hp : (d + 2 * h + 4 * (-(b + c)) + 2 * (-a)) / (3 * √3) ≤ 231 / 1000) :
    |quadraticEval (cubicMatrix a b c d h x y + cubicMatrix a b c d h y y) e| ≤
      (331 / 1000) * (√(sqNorm x + sqNorm y)) ^ 3 * sqNorm e := by
  have he := sqNorm_nonneg e
  have h1 := (mixed_bound a b c d h x y e hc hab ha).trans
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hm (sqNorm_nonneg x)) (Real.sqrt_nonneg _)) he)
  have h2 := (pure_bound a b c d h y e (neg_pos.mpr ha) (by linarith only [hab]) hconc hdh).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hp (pow_nonneg (Real.sqrt_nonneg _) 3)) he)
  calc
    _ = |quadraticEval (cubicMatrix a b c d h x y) e + quadraticEval (cubicMatrix a b c d h y y) e| := by
      congr 1
      simp only [quadraticEval, Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib]
    _ ≤ _ + _ := abs_add_le _ _
    _ ≤ (702 / 1000) * sqNorm x * √(sqNorm y) * sqNorm e +
        (231 / 1000) * (√(sqNorm y)) ^ 3 * sqNorm e := add_le_add h1 h2
    _ = ((702 / 1000) * sqNorm x * √(sqNorm y) + (231 / 1000) * (√(sqNorm y)) ^ 3) * sqNorm e := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (cubic_majorant _ _ (sqNorm_nonneg x) (sqNorm_nonneg y)) he

run_cmd do
  for n in [``cyclicPairs, ``mixedProducts, ``diagonal, ``offDiagonal, ``fromEntries,
      ``cubicMatrix, ``mixed_bound, ``pure_bound, ``cone_cubic] do
    let info ← Lean.getConstInfo n
    if info.type.hasSorry then Lean.throwError m!"{n}: recovery in type"
    if let some value := info.value? then
      if value.hasSorry then Lean.throwError m!"{n}: recovery in value"

#print axioms cyclicPairs
#print axioms mixedProducts
#print axioms diagonal
#print axioms offDiagonal
#print axioms fromEntries
#print axioms cubicMatrix
#print axioms mixed_bound
#print axioms pure_bound
#print axioms cone_cubic

end Bolza.ConeCubicBounds
