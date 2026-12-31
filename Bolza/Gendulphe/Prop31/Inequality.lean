/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

@[expose] public section
namespace Bolza.Gendulphe.Prop31.Inequality

open Real

/-- Section 2.4 in distance-twist coordinates. Both radius arguments are half-lengths. -/
noncomputable def crossing (b h twist : ℝ) : ℝ :=
  cosh b * cosh h * cosh twist + sinh b * sinh h

/-- Step 3's bounding equation is strictly increasing in the nonnegative half-length. -/
theorem root_strictMono {A B : ℝ} (hA : 0 < A) (hB : 0 ≤ B) :
    StrictMonoOn (fun x => A * cosh x + B * sinh x) (Set.Ici 0) := by
  intro x hx y hy hxy
  have hc : cosh x < cosh y := Real.cosh_strictMonoOn hx hy hxy
  exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hc hA)
    (mul_le_mul_of_nonneg_left (Real.sinh_le_sinh.mpr hxy.le) hB)

/-- Step 4's second term is constant in the distance parameter. -/
theorem distance_root_strictMono {A B : ℝ} (hA : 0 < A) :
    StrictMonoOn (fun x => A * cosh x + B) (Set.Ici 0) := by
  intro x hx y hy hxy
  exact add_lt_add_left (mul_lt_mul_of_pos_left (Real.cosh_strictMonoOn hx hy hxy) hA) B

/-- The real inputs to §3.6.4. Names referring to curves denote lengths.
`c = ξ/4`, `e = α₁/2`, `alpha = α₂/2`, `beta = β₂/2`,
`b = α₁'/2`, `h = α₂'/2`, and `j = β₂'/2`.
The two twists are distances modulo the half-twist period `2*c`.
The field `pantsLower` is the scalar consequence of the initial 3-systole
assumption for the pants decomposition using the two torus systoles. -/
structure Inputs (r : ℝ) where
  c : ℝ
  e : ℝ
  a : ℝ
  b : ℝ
  h : ℝ
  j : ℝ
  mu : ℝ
  twist : ℝ
  alpha : ℝ
  beta : ℝ
  a2 : ℝ
  gamma : ℝ
  f : ℝ
  r_nonneg : 0 ≤ r
  c_pos : 0 < c
  e_nonneg : 0 ≤ e
  a_nonneg : 0 ≤ a
  b_nonneg : 0 ≤ b
  h_nonneg : 0 ≤ h
  j_nonneg : 0 ≤ j
  mu_nonneg : 0 ≤ mu
  twist_nonneg : 0 ≤ twist
  alpha_nonneg : 0 ≤ alpha
  beta_nonneg : 0 ≤ beta
  a2_nonneg : 0 ≤ a2
  gamma_nonneg : 0 ≤ gamma
  separating : 467 / 100 ≤ cosh (2 * c)
  c_eq : cosh c = tanh a * sinh r
  r_cap : cosh r ≤ 72 / 25
  f_floor : 72 / 25 ≤ cosh f
  f_pentagon : cosh f = cosh (e / 2) * cosh a
  f_radius_sq : sinh r ^ 2 = cosh f ^ 2 * (2 * (cosh e - 1))
  b_sinh : sinh b * sinh c = cosh e
  b_cosh : cosh b * (tanh a * tanh c) = 1
  systole_cap : cosh alpha ≤ cosh (2 * c / 3) + 1 / 2
  dual_cap : 2 * sinh (c / 3) * sinh h ≤ 1
  mu_cap : mu ≤ c
  pantsLower : 467 / 100 ≤ cosh e ∨ 467 / 100 ≤ cosh alpha ∨
    467 / 100 ≤ crossing b h mu
  alpha_dual : cosh alpha = sinh h * sinh c
  a2_tanh : tanh a2 * (cosh h * tanh c) = 1
  a2_cosh : cosh a2 * (tanh alpha * tanh h) = 1
  beta_cap : cosh beta ≤ cosh (alpha / 2) * cosh a2
  beta_dual : cosh beta = sinh j * sinh c
  twist_cap : twist ≤ 4 * c / 3 - mu
  gamma_eq : cosh (gamma / 2) = crossing b j twist

/-- All three cuffs of the second pants decomposition are strictly short. -/
def Statement (r : ℝ) : Prop :=
  ∀ g : Inputs r, cosh g.e < 467 / 100 ∧ cosh g.beta < 467 / 100 ∧
    cosh (g.gamma / 2) < 467 / 100

end Bolza.Gendulphe.Prop31.Inequality
