/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section
noncomputable section
set_option autoImplicit false

/-!
# Baseline budget from an eigen/perturbation split of the cone frame

The accepted regional consumer `T3NativeDirectDeficitRegionsVerified.PrimitiveRegions`
keeps a baseline slot

  `∀ u, ‖u‖ = 1 → baselineDefect D0 M0 Λ (T u) (T u) ≤ b0`,  `T = tripleMap b cone`.

Here `baselineDefect D0 M0 Λ = D0 - Λ • M0` and `tripleMap b cone = b.toBasis.constr ℝ cone`
(both by definition). This module stays Mathlib-only and states its results with those
defining expressions, so a later caller can pass them to that slot by `exact`.

Mathematical content: if `cone i = E i + Δ i`, each `E i` satisfies the bilinear eigenidentity
`D0 (E i) v = Λ * M0 (E i) v` against EVERY `v`, `D0` and `M0` are symmetric, and the
defect form is bounded by `K * h x * h y` for some size function `h` (physically the full-H1
norm), then the eigen part drops out and every unit direction has defect at most
`3 * K * δ ^ 2` when `h (Δ i) ≤ δ`. With `δ = Cδ * t` this is `(3 * K * Cδ ^ 2) * t ^ 2`.

No physical input is asserted. The caller must still prove, on the SAME actual trials:
that `E i` lies in the actual first eigenspace with `Λ` the actual eigenvalue, the full-H1
bilinear bound for `D0 - Λ • M0`, and a uniform `O(t)` H1 bound on `Δ i`. A fixed nonzero
`Δ` gives no `t ^ 2` budget. The factor three comes from `(∑ |c i|) ^ 2 ≤ 3 * ∑ c i ^ 2`.
-/

namespace Bolza.T3NativeBaselineEigen

section Forms
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- An eigenidentity in the first slot and symmetry cancel both cross terms. -/
theorem quad_eigen_add (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (hB : ∀ x y, B x y = B y x)
    (e d : V) (he : ∀ v, B e v = 0) : B (e+d) (e+d) = B d d := by
  have h1 : B (e+d) (e+d) = B e e+B e d+(B d e+B d d) := by
    simp only [map_add, LinearMap.add_apply]
    ring
  rw [h1, he, he, hB d e, he]
  ring

/-- The bilinear eigenidentity against every test makes the defect vanish. -/
theorem defect_eigen (D0 M0 : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (Λ : ℝ) (e : V)
    (he : ∀ v, D0 e v = Λ*M0 e v) (v : V) : (D0-Λ • M0) e v = 0 := by
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, he]
  ring

theorem defect_symm (D0 M0 : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (Λ : ℝ)
    (hD : ∀ x y, D0 x y = D0 y x) (hM : ∀ x y, M0 x y = M0 y x) (x y : V) :
    (D0-Λ • M0) x y = (D0-Λ • M0) y x := by
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, hD x y, hM x y]

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]

theorem constr_apply (b : OrthonormalBasis (Fin 3) ℝ U) (triple : Fin 3 → V) (u : U) :
    b.toBasis.constr ℝ triple u = ∑ i, b.toBasis.equivFun u i • triple i :=
  b.toBasis.constr_apply_fintype ℝ triple u

/-- Orthonormal coordinates have squared sum equal to the squared norm. -/
theorem coeff_sq_sum (b : OrthonormalBasis (Fin 3) ℝ U) (u : U) :
    ∑ i, (b.toBasis.equivFun u i)^2 = ‖u‖^2 := by
  have h := b.sum_sq_norm_inner_right u
  simp only [Real.norm_eq_abs, sq_abs] at h
  rw [← h]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Module.Basis.equivFun_apply, OrthonormalBasis.coe_toBasis_repr_apply]
  rw [OrthonormalBasis.repr_apply_apply]

/-- The eigen part of the frame drops out of the quadratic form. -/
theorem frame_eigen_drop (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (hB : ∀ x y, B x y = B y x)
    (b : OrthonormalBasis (Fin 3) ℝ U) (cone E Δ : Fin 3 → V)
    (hsplit : ∀ i, cone i = E i+Δ i) (hE : ∀ i v, B (E i) v = 0) (u : U) :
    B (b.toBasis.constr ℝ cone u) (b.toBasis.constr ℝ cone u) =
      B (b.toBasis.constr ℝ Δ u) (b.toBasis.constr ℝ Δ u) := by
  have hT : b.toBasis.constr ℝ cone u =
      b.toBasis.constr ℝ E u+b.toBasis.constr ℝ Δ u := by
    simp only [constr_apply, hsplit, smul_add, Finset.sum_add_distrib]
  have he : ∀ v, B (b.toBasis.constr ℝ E u) v = 0 := by
    intro v
    simp [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, hE]
  rw [hT]
  exact quad_eigen_add B hB _ _ he

/-- Entry bounds on the perturbation frame give a unit bound with factor three. -/
theorem frame_entry_bound (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (b : OrthonormalBasis (Fin 3) ℝ U) (Δ : Fin 3 → V) (β : ℝ)
    (hβ : ∀ i j, |B (Δ i) (Δ j)| ≤ β) (u : U) :
    B (b.toBasis.constr ℝ Δ u) (b.toBasis.constr ℝ Δ u) ≤ 3*β*‖u‖^2 := by
  set c := b.toBasis.equivFun u
  have hexp : B (b.toBasis.constr ℝ Δ u) (b.toBasis.constr ℝ Δ u) =
      ∑ i, ∑ j, c i*c j*B (Δ i) (Δ j) := by
    simp only [constr_apply, map_sum, map_smul, LinearMap.sum_apply,
      LinearMap.smul_apply, smul_eq_mul, c, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hterm : ∀ i j, c i*c j*B (Δ i) (Δ j) ≤ β*(|c i| * |c j|) := by
    intro i j
    calc c i*c j*B (Δ i) (Δ j) ≤ |c i*c j*B (Δ i) (Δ j)| := le_abs_self _
      _ = |c i| * |c j| * |B (Δ i) (Δ j)| := by rw [abs_mul, abs_mul]
      _ ≤ |c i| * |c j| * β := by
          exact mul_le_mul_of_nonneg_left (hβ i j) (by positivity)
      _ = β*(|c i| * |c j|) := by ring
  have hsum : ∑ i, ∑ j, β*(|c i| * |c j|) = β*(∑ i, |c i|)^2 := by
    rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]
  have hcs : (∑ i, |c i|)^2 ≤ 3*∑ i, (c i)^2 := by
    simp only [Fin.sum_univ_three]
    have h0 := sq_abs (c 0); have h1 := sq_abs (c 1); have h2 := sq_abs (c 2)
    nlinarith [sq_nonneg (|c 0| - |c 1|), sq_nonneg (|c 1| - |c 2|),
      sq_nonneg (|c 0| - |c 2|)]
  have hβ0 : 0 ≤ β := le_trans (abs_nonneg _) (hβ 0 0)
  rw [hexp, ← coeff_sq_sum b u]
  calc ∑ i, ∑ j, c i*c j*B (Δ i) (Δ j) ≤ ∑ i, ∑ j, β*(|c i| * |c j|) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hterm i j
    _ = β*(∑ i, |c i|)^2 := hsum
    _ ≤ β*(3*∑ i, (c i)^2) := mul_le_mul_of_nonneg_left hcs hβ0
    _ = 3*β*∑ i, (b.toBasis.equivFun u i)^2 := by ring

/-- A bilinear size bound turns the perturbation size into an entry bound. -/
theorem entry_of_size (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (h : V → ℝ) (K δ : ℝ) (Δ : Fin 3 → V)
    (hK : 0 ≤ K) (hcont : ∀ x y, |B x y| ≤ K*(h x*h y))
    (hh : ∀ i, 0 ≤ h (Δ i)) (hδ : ∀ i, h (Δ i) ≤ δ) (i j : Fin 3) :
    |B (Δ i) (Δ j)| ≤ K*δ^2 := by
  have hδ0 : 0 ≤ δ := le_trans (hh i) (hδ i)
  calc |B (Δ i) (Δ j)| ≤ K*(h (Δ i)*h (Δ j)) := hcont _ _
    _ ≤ K*(δ*δ) := mul_le_mul_of_nonneg_left
        (mul_le_mul (hδ i) (hδ j) (hh j) hδ0) hK
    _ = K*δ^2 := by ring

/-- Unit baseline budget in the exact shape of the regional consumer's baseline slot. -/
theorem baseline_budget (D0 M0 : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (Λ : ℝ)
    (hD : ∀ x y, D0 x y = D0 y x) (hM : ∀ x y, M0 x y = M0 y x)
    (b : OrthonormalBasis (Fin 3) ℝ U) (cone E Δ : Fin 3 → V)
    (hsplit : ∀ i, cone i = E i+Δ i) (hE : ∀ i v, D0 (E i) v = Λ*M0 (E i) v)
    (h : V → ℝ) (K δ : ℝ) (hK : 0 ≤ K)
    (hcont : ∀ x y, |(D0-Λ • M0) x y| ≤ K*(h x*h y))
    (hh : ∀ i, 0 ≤ h (Δ i)) (hδ : ∀ i, h (Δ i) ≤ δ) :
    ∀ u : U, ‖u‖=1 →
      (D0-Λ • M0) (b.toBasis.constr ℝ cone u) (b.toBasis.constr ℝ cone u) ≤ 3*K*δ^2 := by
  intro u hu
  rw [frame_eigen_drop _ (defect_symm D0 M0 Λ hD hM) b cone E Δ hsplit
    (fun i v => defect_eigen D0 M0 Λ (E i) (hE i) v) u]
  have := frame_entry_bound (D0-Λ • M0) b Δ (K*δ^2)
    (entry_of_size _ h K δ Δ hK hcont hh hδ) u
  rw [hu] at this
  linarith

/-- A linear perturbation size gives the quadratic parameter budget. -/
theorem baseline_budget_rate (D0 M0 : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (Λ : ℝ)
    (hD : ∀ x y, D0 x y = D0 y x) (hM : ∀ x y, M0 x y = M0 y x)
    (b : OrthonormalBasis (Fin 3) ℝ U) (cone E Δ : Fin 3 → V)
    (hsplit : ∀ i, cone i = E i+Δ i) (hE : ∀ i v, D0 (E i) v = Λ*M0 (E i) v)
    (h : V → ℝ) (K Cδ t : ℝ) (hK : 0 ≤ K)
    (hcont : ∀ x y, |(D0-Λ • M0) x y| ≤ K*(h x*h y))
    (hh : ∀ i, 0 ≤ h (Δ i)) (hδ : ∀ i, h (Δ i) ≤ Cδ*t) :
    ∀ u : U, ‖u‖=1 →
      (D0-Λ • M0) (b.toBasis.constr ℝ cone u) (b.toBasis.constr ℝ cone u) ≤
        (3*K*Cδ^2)*t^2 := by
  intro u hu
  have := baseline_budget D0 M0 Λ hD hM b cone E Δ hsplit hE h K (Cδ*t) hK hcont hh hδ u hu
  calc _ ≤ 3*K*(Cδ*t)^2 := this
    _ = (3*K*Cδ^2)*t^2 := by ring

/-- If the frame itself is a true eigenframe, every direction has zero baseline defect.
This is the `b0 = 0` instantiation; it needs no perturbation size and no symmetry. -/
theorem eigen_frame_defect_zero (D0 M0 : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (Λ : ℝ)
    (b : OrthonormalBasis (Fin 3) ℝ U) (E : Fin 3 → V)
    (hE : ∀ i v, D0 (E i) v = Λ*M0 (E i) v) (u : U) :
    (D0-Λ • M0) (b.toBasis.constr ℝ E u) (b.toBasis.constr ℝ E u) = 0 := by
  rw [constr_apply]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
    defect_eigen D0 M0 Λ (E _) (hE _), smul_eq_mul, mul_zero, Finset.sum_const_zero]

/-- A weak operator identity with eigen data gives the bilinear eigenidentity against
EVERY test. Physically `sv` is the full-H1 value map and `f` the operator value. -/
theorem eigen_of_weak {L : Type*} [NormedAddCommGroup L] [InnerProductSpace ℝ L]
    (D0 M0 : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (sv : V → L)
    (hM : ∀ x y, M0 x y = inner ℝ (sv x) (sv y)) (Λ : ℝ) (e : V) (f : L)
    (hw : ∀ v, D0 e v = inner ℝ f (sv v)) (hf : f = Λ • sv e) :
    ∀ v, D0 e v = Λ*M0 e v := by
  intro v
  rw [hw v, hf, hM, real_inner_smul_left]

end Forms

section Split
variable {V : Type*} [NormedAddCommGroup V] [Module ℝ V]
variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]

/-- Cauchy-Schwarz for a symmetric positive semidefinite bilinear form. -/
theorem psd_sq_le (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (hB : ∀ x y, B x y = B y x)
    (hpos : ∀ x, 0 ≤ B x x) (x y : V) : (B x y)^2 ≤ B x x*B y y := by
  have hq : ∀ r : ℝ, 0 ≤ B y y*(r*r)+(2*B x y)*r+B x x := by
    intro r
    have h := hpos (x+r • y)
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      smul_eq_mul] at h
    rw [hB y x] at h
    linarith
  have hd := discrim_le_zero hq
  unfold discrim at hd
  nlinarith [hd]

/-- A form dominated by the squared norm is bounded by the norm product. -/
theorem form_abs_le (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (hB : ∀ x y, B x y = B y x)
    (hpos : ∀ x, 0 ≤ B x x) (hle : ∀ x, B x x ≤ ‖x‖^2) (x y : V) :
    |B x y| ≤ ‖x‖*‖y‖ := by
  have h1 := psd_sq_le B hB hpos x y
  have h2 : B x x*B y y ≤ (‖x‖*‖y‖)^2 := by
    rw [mul_pow]
    exact mul_le_mul (hle x) (hle y) (hpos y) (by positivity)
  have h3 := sq_le_sq.mp (h1.trans h2)
  rwa [abs_of_nonneg (by positivity : (0:ℝ) ≤ ‖x‖*‖y‖)] at h3

/-- Full-H1 defect bound: if the energy and mass forms are positive semidefinite and
symmetric, and their diagonal sum is the squared norm (the actual graph norm identity
`LocalMaximalitySourceMeanZero.graph_norm_energy`), then `D0 - Λ M0` has constant `1+|Λ|`. -/
theorem split_defect_bound (D0 M0 : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (Λ : ℝ)
    (hD : ∀ x y, D0 x y = D0 y x) (hM : ∀ x y, M0 x y = M0 y x)
    (hDp : ∀ x, 0 ≤ D0 x x) (hMp : ∀ x, 0 ≤ M0 x x)
    (hsum : ∀ x, ‖x‖^2 = M0 x x+D0 x x) (x y : V) :
    |(D0-Λ • M0) x y| ≤ (1+|Λ|)*(‖x‖*‖y‖) := by
  have hnD : ∀ z, D0 z z ≤ ‖z‖^2 := fun z => by linarith [hsum z, hMp z]
  have hnM : ∀ z, M0 z z ≤ ‖z‖^2 := fun z => by linarith [hsum z, hDp z]
  have a := form_abs_le D0 hD hDp hnD x y
  have b := form_abs_le M0 hM hMp hnM x y
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
  calc |D0 x y-Λ*M0 x y| ≤ |D0 x y|+|Λ*M0 x y| := abs_sub _ _
    _ = |D0 x y|+|Λ| * |M0 x y| := by rw [abs_mul]
    _ ≤ ‖x‖*‖y‖+|Λ| * (‖x‖*‖y‖) :=
        add_le_add a (mul_le_mul_of_nonneg_left b (abs_nonneg _))
    _ = (1+|Λ|)*(‖x‖*‖y‖) := by ring

/-- Baseline budget with the full-H1 norm as the size: an `O(t)` H1 perturbation
of a true eigen frame gives `3*(1+|Λ|)*Cδ^2*t^2` on every unit direction. -/
theorem split_budget_rate (D0 M0 : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (Λ : ℝ)
    (hD : ∀ x y, D0 x y = D0 y x) (hM : ∀ x y, M0 x y = M0 y x)
    (hDp : ∀ x, 0 ≤ D0 x x) (hMp : ∀ x, 0 ≤ M0 x x)
    (hsum : ∀ x, ‖x‖^2 = M0 x x+D0 x x)
    (b : OrthonormalBasis (Fin 3) ℝ U) (cone E Δ : Fin 3 → V)
    (hsplit : ∀ i, cone i = E i+Δ i) (hE : ∀ i v, D0 (E i) v = Λ*M0 (E i) v)
    (Cδ t : ℝ) (hδ : ∀ i, ‖Δ i‖ ≤ Cδ*t) :
    ∀ u : U, ‖u‖=1 →
      (D0-Λ • M0) (b.toBasis.constr ℝ cone u) (b.toBasis.constr ℝ cone u) ≤
        (3*(1+|Λ|)*Cδ^2)*t^2 :=
  baseline_budget_rate D0 M0 Λ hD hM b cone E Δ hsplit hE (fun x => ‖x‖) (1+|Λ|) Cδ t
    (by positivity) (split_defect_bound D0 M0 Λ hD hM hDp hMp hsum)
    (fun i => norm_nonneg _) hδ

end Split

/-- Nonvacuous instance of the split bound on `ℝ`: halves of the product form, `Λ = 2`. -/
theorem example_split (x y : ℝ) :
    |(((1/2:ℝ) • LinearMap.mul ℝ ℝ)-(2:ℝ) • ((1/2:ℝ) • LinearMap.mul ℝ ℝ)) x y| ≤
      (1+|(2:ℝ)|)*(‖x‖*‖y‖) := by
  refine split_defect_bound _ _ 2 (fun x y => by simp [mul_comm]) (fun x y => by simp [mul_comm])
    (fun x => by simp; nlinarith [mul_self_nonneg x])
    (fun x => by simp; nlinarith [mul_self_nonneg x]) ?_ x y
  intro x
  simp only [LinearMap.smul_apply, LinearMap.mul_apply', smul_eq_mul, Real.norm_eq_abs, sq_abs]
  ring

/-- Nonvacuous instance: nonzero defect form `2xy` on `ℝ`, zero eigen part, size `t`. -/
theorem example_budget (t : ℝ) (ht : 0 ≤ t) :
    ∀ u : EuclideanSpace ℝ (Fin 3), ‖u‖=1 →
      ((3:ℝ) • LinearMap.mul ℝ ℝ-(1:ℝ) • LinearMap.mul ℝ ℝ)
        ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.constr ℝ (fun _ => t) u)
        ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.constr ℝ (fun _ => t) u) ≤
          (3*2*1^2)*t^2 := by
  refine baseline_budget_rate ((3:ℝ) • LinearMap.mul ℝ ℝ) (LinearMap.mul ℝ ℝ) 1
    (fun x y => by simp [mul_comm]) (fun x y => by simp [mul_comm])
    _ (fun _ => t) (fun _ => 0) (fun _ => t) (fun i => by simp) (fun i v => by simp)
    (fun x => |x|) 2 1 t (by norm_num) ?_ (fun i => abs_nonneg _)
    (fun i => by simp [abs_of_nonneg ht])
  intro x y
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.mul_apply', smul_eq_mul]
  rw [show (3:ℝ)*(x*y)-1*(x*y) = 2*(x*y) by ring, abs_mul, abs_mul]
  norm_num

end Bolza.T3NativeBaselineEigen
