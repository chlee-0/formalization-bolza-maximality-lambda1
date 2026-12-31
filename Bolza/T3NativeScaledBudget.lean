/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.GradientForm
public import Bolza.TestForms

@[expose] public section
noncomputable section
set_option autoImplicit false

/-!
# Scaled Beltrami family: polynomial cone budget, common radius and spectral rate

`T3NativeEigenframeExplicitSlots.NativeEigenSlots` bounds every eigenframe slot by
powers of the SAME pointwise Beltrami bound k. This module supplies the remaining
scalar links for a coefficient `mu = t • nu` with `‖nu‖ ≤ C` almost everywhere:

* `scaled_bound`: the pointwise bound k := C * t holds for `t • nu`.
* `cone_budget_poly`: with Λ = lam, b0 = 0 and the explicit slot values
  (q2 = 2k²lam, mass2 = k², q3 = 2k³lam, q4 = 2k⁴/(1-k)·lam,
  r = k²·sqrt M, lower = (1-k²)·M), the consumer's FULL cone cost
  `(b0+q2+Λ*mass2)+q3+(q4+Λ*(r^2/lower))` is at most
  `(3 lam C²) t² + (2 lam C³) t³ + ((16/3) lam C⁴) t⁴` when k ≤ C t ≤ 1/2.
* `exists_common_radius`: ONE scalar R from the constants alone satisfies both
  strict radius inequalities of the consumer and C R ≤ 1/2.
* `l2Form_scaled`: the first-order form Q1 of `t • nu` is `t` times that of `nu`.
* `exists_eigenvalue_le_of_unit`, `regional_eigenvalue`, `scaled_rate`: a unit
  Rayleigh witness `L1 u u ≤ -rho` for the t-independent pulled form gives an
  eigenvalue `≤ -(rho*t)` of the pulled form at `t • nu`, in the consumer's
  `TestForms.matrix_isHermitian` shape. `rate_slot` gives `rho*Y*t ≤ rho*t`.

All statements are conditional scalar/linear-algebra links. They do not construct
the actual harmonic Beltrami family, prove a uniform sup bound C over unit WP
directions, prove the negative cone Rayleigh value rho of the actual pulled Q1,
verify the kernel inequality, or give WP coverage or local maximality.
The radius R is qualitative and separate from the harmonic-chart WP norm
radius 0.2483 and from WP distance.
-/

namespace Bolza.T3NativeScaledBudget

open MeasureTheory
open scoped InnerProductSpace

/-- The explicit eigenframe cone cost is a polynomial budget once k ≤ C t ≤ 1/2. -/
theorem cone_budget_poly (lam C t k M : ℝ) (hlam : 0 ≤ lam)
    (hk : 0 ≤ k) (hkt : k ≤ C*t) (hsmall : C*t ≤ 1/2) (hM : 0 < M) :
    ((0:ℝ)+2*k^2*lam+lam*k^2)+2*k^3*lam+
        (2*k^4/(1-k)*lam+lam*((k^2*Real.sqrt M)^2/((1-k^2)*M))) ≤
      (3*lam*C^2)*t^2+(2*lam*C^3)*t^3+((16/3)*lam*C^4)*t^4 := by
  have hkh : k ≤ 1/2 := le_trans hkt hsmall
  have hk1 : 0 < 1-k := by linarith
  have hk2 : 0 < 1-k^2 := by nlinarith
  have hq : 2*k^4/(1-k) ≤ 4*k^4 := by
    rw [div_le_iff₀ hk1]
    have : 0 ≤ k^4 := by positivity
    nlinarith
  have hr : (k^2*Real.sqrt M)^2/((1-k^2)*M) = k^4/(1-k^2) := by
    rw [mul_pow, Real.sq_sqrt hM.le]
    field_simp
  have hr2 : k^4/(1-k^2) ≤ (4/3)*k^4 := by
    rw [div_le_iff₀ hk2]
    have h4 : 0 ≤ k^4 := by positivity
    have hks : k^2 ≤ 1/4 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hks h4]
  have p2 : k^2 ≤ (C*t)^2 := pow_le_pow_left₀ hk hkt 2
  have p3 : k^3 ≤ (C*t)^3 := pow_le_pow_left₀ hk hkt 3
  have p4 : k^4 ≤ (C*t)^4 := pow_le_pow_left₀ hk hkt 4
  rw [hr]
  have e1 : 2*k^4/(1-k)*lam ≤ 4*k^4*lam := mul_le_mul_of_nonneg_right hq hlam
  have e2 : lam*(k^4/(1-k^2)) ≤ lam*((4/3)*k^4) := mul_le_mul_of_nonneg_left hr2 hlam
  have f2 : k^2*lam ≤ (C*t)^2*lam := mul_le_mul_of_nonneg_right p2 hlam
  have f3 : k^3*lam ≤ (C*t)^3*lam := mul_le_mul_of_nonneg_right p3 hlam
  have f4 : k^4*lam ≤ (C*t)^4*lam := mul_le_mul_of_nonneg_right p4 hlam
  have hexp : (3*lam*C^2)*t^2+(2*lam*C^3)*t^3+((16/3)*lam*C^4)*t^4 =
      3*((C*t)^2*lam)+2*((C*t)^3*lam)+(16/3)*((C*t)^4*lam) := by ring
  rw [hexp]
  nlinarith

/-- ONE scalar radius from the constants alone: both strict radius inequalities
and the smallness C*R ≤ 1/2. Uniform constants give a direction-independent radius. -/
theorem exists_common_radius (A2 A3 A4 e2 e3 B4 C target d : ℝ)
    (h2 : 0 ≤ A2) (h3 : 0 ≤ A3) (h4 : 0 ≤ A4) (he3 : 0 ≤ e3) (hB4 : 0 ≤ B4)
    (hC : 0 ≤ C) (htarget : 0 < target) (hd : e2 < d) :
    ∃ R : ℝ, 0 < R ∧ R ≤ 1 ∧ C*R ≤ 1/2 ∧
      A2*R+A3*R^2+A4*R^3 < target ∧ e2+e3*R+B4*R^2 < d := by
  set S := A2+A3+A4
  set E := e3+B4
  have hS : 0 ≤ S := by positivity
  have hE : 0 ≤ E := by positivity
  set R := min 1 (min (1/(2*C+1)) (min (target/(S+1)) ((d-e2)/(E+1)))) with hRdef
  have hR1 : R ≤ 1 := min_le_left _ _
  have hRC : R ≤ 1/(2*C+1) := le_trans (min_le_right _ _) (min_le_left _ _)
  have hRt : R ≤ target/(S+1) :=
    le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
  have hRd : R ≤ (d-e2)/(E+1) :=
    le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
  have hR0 : 0 < R := by
    have a : (0:ℝ) < 1/(2*C+1) := by positivity
    have b : 0 < target/(S+1) := by positivity
    have c : 0 < (d-e2)/(E+1) := div_pos (by linarith) (by positivity)
    exact lt_min one_pos (lt_min a (lt_min b c))
  refine ⟨R, hR0, hR1, ?_, ?_, ?_⟩
  · have := mul_le_mul_of_nonneg_left hRC hC
    have h' : C*(1/(2*C+1)) ≤ 1/2 := by
      rw [mul_one_div, div_le_iff₀ (by positivity)]
      linarith
    linarith
  · have hR2 : R^2 ≤ R := by nlinarith
    have hR3 : R^3 ≤ R := by nlinarith [pow_le_one₀ hR0.le hR1 (n:=2)]
    have hpoly : A2*R+A3*R^2+A4*R^3 ≤ S*R := by
      have := mul_le_mul_of_nonneg_left hR2 h3
      have := mul_le_mul_of_nonneg_left hR3 h4
      simp only [S]; nlinarith
    have hSR : S*R ≤ S*(target/(S+1)) := mul_le_mul_of_nonneg_left hRt hS
    have hlt : S*(target/(S+1)) < target := by
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
      nlinarith
    linarith
  · have hR2 : R^2 ≤ R := by nlinarith
    have hlin : e3*R+B4*R^2 ≤ E*R := by
      have := mul_le_mul_of_nonneg_left hR2 hB4
      simp only [E]; nlinarith
    have hER : E*R ≤ E*((d-e2)/(E+1)) := mul_le_mul_of_nonneg_left hRd hE
    have hlt : E*((d-e2)/(E+1)) < d-e2 := by
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
      nlinarith
    linarith

/-- Pointwise bound of a real multiple of a coefficient. -/
theorem scaled_bound {X : Type*} [MeasurableSpace X] (vol : Measure X) (nu : X → ℂ)
    (C t : ℝ) (ht : 0 ≤ t) (hnu : ∀ᵐ p ∂vol, ‖nu p‖ ≤ C) :
    ∀ᵐ p ∂vol, ‖(t • nu) p‖ ≤ C*t := by
  filter_upwards [hnu] with p hp
  rw [Pi.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht]
  nlinarith [norm_nonneg (nu p)]

/-- The actual first-order form is linear in the real scale of the coefficient. -/
theorem l2Form_scaled {X V : Type*} [MeasurableSpace X] [AddCommGroup V] [Module ℝ V]
    (vol : Measure X) (d : V →ₗ[ℝ] (X → ℂ)) (hd : ∀ u, MemLp (d u) 2 vol)
    (nu : X → ℂ) (C t k : ℝ)
    (hnu : AEStronglyMeasurable nu vol) (hb : ∀ᵐ p ∂vol, ‖nu p‖ ≤ C)
    (hmu : AEStronglyMeasurable (t • nu) vol) (hbt : ∀ᵐ p ∂vol, ‖(t • nu) p‖ ≤ k)
    (u v : V) :
    GradientForm.l2Form vol d hd (t • nu) k hmu hbt u v =
      t * GradientForm.l2Form vol d hd nu C hnu hb u v := by
  change FormPullback.variation vol (t • nu) (d u) (d v) =
    t * FormPullback.variation vol nu (d u) (d v)
  have h := FormPullback.variation_smul vol t 1 1 nu (d u) (d v)
  simp only [one_smul, mul_one] at h
  exact h

section Spectral
variable {n : Type*} [Fintype n] [DecidableEq n]
  {B : Matrix n n ℝ} (hB : B.IsHermitian)

theorem quadratic_eq_sum (v : EuclideanSpace ℝ n) :
    SpectralWitness.quadratic B v =
      ∑ i, hB.eigenvalues i * ⟪hB.eigenvectorBasis i, v⟫_ℝ ^ 2 := by
  set e := hB.eigenvectorBasis
  have heig : ∀ i, B.toEuclideanLin (e i) = hB.eigenvalues i • e i := by
    intro i
    apply WithLp.ofLp_injective
    exact hB.mulVec_eigenvectorBasis i
  have hBv : B.toEuclideanLin v = ∑ i, (⟪e i, v⟫_ℝ * hB.eigenvalues i) • e i := by
    conv_lhs => rw [← e.sum_repr' v]
    simp only [map_sum, map_smul, heig, smul_smul]
  rw [SpectralWitness.quadratic, hBv, inner_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_smul_right, real_inner_comm]
  ring

theorem bottom_le_quadratic [Nonempty n] (v : EuclideanSpace ℝ n) :
    SpectralWitness.bottomValue hB * ‖v‖ ^ 2 ≤ SpectralWitness.quadratic B v := by
  have hp := hB.eigenvectorBasis.sum_sq_norm_inner_right v
  simp only [Real.norm_eq_abs, sq_abs] at hp
  rw [quadratic_eq_sum hB, ← hp, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_right (SpectralWitness.bottomValue_le hB i) (sq_nonneg _)

/-- A unit Rayleigh witness bounds some eigenvalue (the converse of `unit_witness`). -/
theorem exists_eigenvalue_le_of_unit [Nonempty n] (s : ℝ) (v : EuclideanSpace ℝ n) (hv : ‖v‖ = 1)
    (hq : SpectralWitness.quadratic B v ≤ -s) : ∃ i, hB.eigenvalues i ≤ -s := by
  refine ⟨SpectralWitness.bottomIndex hB, ?_⟩
  have h := bottom_le_quadratic hB v
  rw [hv, one_pow, mul_one] at h
  exact le_trans h hq

end Spectral

section Regional
variable {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℝ U]

/-- The consumer's eigenvalue hypothesis from one unit test direction. -/
theorem regional_eigenvalue (b : OrthonormalBasis (Fin 3) ℝ U)
    (L : U →ₗ[ℝ] U →ₗ[ℝ] ℝ) (hL : ∀ v w, L v w = L w v) (s : ℝ) (u : U)
    (hu : ‖u‖ = 1) (hLu : L u u ≤ -s) :
    ∃ i, (TestForms.matrix_isHermitian b (LinearMap.id : U →ₗ[ℝ] U) L hL).eigenvalues i ≤ -s := by
  have he := TestForms.eval_eq_quadratic b (LinearMap.id : U →ₗ[ℝ] U) L u
  simp only [LinearMap.id_apply] at he
  refine exists_eigenvalue_le_of_unit _ s (b.repr u) ?_ ?_
  · rw [LinearIsometryEquiv.norm_map, hu]
  · rw [← he]; exact hLu

/-- Linear scaling of the pulled first-order form gives a linear spectral rate. -/
theorem scaled_rate (b : OrthonormalBasis (Fin 3) ℝ U)
    (Lt L1 : U →ₗ[ℝ] U →ₗ[ℝ] ℝ) (hL : ∀ v w, Lt v w = Lt w v) (t rho : ℝ) (ht : 0 ≤ t)
    (hscale : ∀ v w, Lt v w = t * L1 v w) (u : U) (hu : ‖u‖ = 1) (hrho : L1 u u ≤ -rho) :
    ∃ i, (TestForms.matrix_isHermitian b (LinearMap.id : U →ₗ[ℝ] U) Lt hL).eigenvalues i ≤
      -(rho*t) := by
  refine regional_eigenvalue b Lt hL (rho*t) u hu ?_
  rw [hscale]
  nlinarith [mul_le_mul_of_nonneg_left hrho ht]

end Regional

/-- The consumer's rate slot with rate := rho and spectralRate := rho * t. -/
theorem rate_slot (rho X Y t : ℝ) (hrho : 0 ≤ rho) (ht : 0 ≤ t) (hY : 0 ≤ Y)
    (hXY : X^2+Y^2 = 1) : rho*Y*t ≤ rho*t := by
  have hY1 : Y ≤ 1 := by nlinarith
  have := mul_le_mul_of_nonneg_left hY1 (mul_nonneg hrho ht)
  nlinarith

section Example

/-- Nonvacuous instance: the negative inner product form scaled by t. -/
def exampleForm (t : ℝ) :
    EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ :=
  t • (-(innerₗ (EuclideanSpace ℝ (Fin 3))))

theorem exampleForm_symm (t : ℝ) (v w : EuclideanSpace ℝ (Fin 3)) :
    exampleForm t v w = exampleForm t w v := by
  show t • -(⟪v, w⟫_ℝ) = t • -(⟪w, v⟫_ℝ)
  rw [real_inner_comm]

theorem example_rate (t : ℝ) (ht : 0 ≤ t) :
    ∃ i, (TestForms.matrix_isHermitian (EuclideanSpace.basisFun (Fin 3) ℝ)
      (LinearMap.id : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3))
      (exampleForm t) (exampleForm_symm t)).eigenvalues i ≤ -(1*t) := by
  refine scaled_rate (EuclideanSpace.basisFun (Fin 3) ℝ) (exampleForm t)
    (-(innerₗ (EuclideanSpace ℝ (Fin 3)))) (exampleForm_symm t) t 1 ht
    (fun v w => by simp [exampleForm]) (EuclideanSpace.single 0 1) (by simp) ?_
  simp

end Example

end Bolza.T3NativeScaledBudget
