/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.FormTransfer

@[expose] public section
noncomputable section
namespace Bolza.BilinearTransfer
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Signed bilinear forms may be controlled by a positive form; positivity of a
itself is not required. The domination inequality is an explicit analytic input. -/
theorem transfer_of_energy_le (q a : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hbound : ∀ u v, |a u v| ≤ M * Real.sqrt (q u u) * Real.sqrt (q v v))
    (u v u' v' : V) (Eu Ev : ℝ)
    (hEu : q (u' - u) (u' - u) ≤ Eu) (hEv : q (v' - v) (v' - v) ≤ Ev) :
    |a u' v' - a u v| ≤ M *
      (Real.sqrt Eu * Real.sqrt (q v v) + Real.sqrt (q u u) * Real.sqrt Ev +
        Real.sqrt Eu * Real.sqrt Ev) := by
  have hid : a u' v' - a u v =
      a (u' - u) v + a u (v' - v) + a (u' - u) (v' - v) := by
    simp only [map_sub, LinearMap.sub_apply]
    ring
  have hu := Real.sqrt_le_sqrt hEu
  have hv := Real.sqrt_le_sqrt hEv
  calc
    _ ≤ |a (u' - u) v| + |a u (v' - v)| + |a (u' - u) (v' - v)| := by
      rw [hid]
      exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ M * Real.sqrt (q (u' - u) (u' - u)) * Real.sqrt (q v v) +
        M * Real.sqrt (q u u) * Real.sqrt (q (v' - v) (v' - v)) +
        M * Real.sqrt (q (u' - u) (u' - u)) * Real.sqrt (q (v' - v) (v' - v)) :=
      add_le_add (add_le_add (hbound _ _) (hbound _ _)) (hbound _ _)
    _ ≤ M * Real.sqrt Eu * Real.sqrt (q v v) +
        M * Real.sqrt (q u u) * Real.sqrt Ev + M * Real.sqrt Eu * Real.sqrt Ev := by
      apply add_le_add
      · exact add_le_add
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu hM) (Real.sqrt_nonneg _))
          (mul_le_mul_of_nonneg_left hv (mul_nonneg hM (Real.sqrt_nonneg _)))
      · exact mul_le_mul (mul_le_mul_of_nonneg_left hu hM) hv
          (Real.sqrt_nonneg _) (mul_nonneg hM (Real.sqrt_nonneg _))
    _ = _ := by ring

end Bolza.BilinearTransfer

namespace Bolza.FormTransfer
open Orthonormalization
open scoped InnerProductSpace
variable {U H n : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  [FiniteDimensional ℝ U] [CompleteSpace U]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [Fintype n] [DecidableEq n]
  (b : OrthonormalBasis n ℝ U) (V E : Submodule ℝ H) [E.HasOrthogonalProjection]
  (Q : U →ₗᵢ[ℝ] H)
  (hQ : ∀ x, Q x ∈ V) (hpres : ∀ v : V, E.starProjection (v : H) ∈ V)
  (q : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (Λ : ℝ)
  (hsym : ∀ u v, q u v = q v u)
  (heigen : ∀ (e v : V), (e : H) ∈ E → q e v = Λ * ⟪e, v⟫_ℝ)

def polarEnergyBudget (γ ε : ℝ) (x : U) : ℝ :=
  Λ * (((1 / Real.sqrt (1 - ε ^ 2)) ^ 2 * ε ^ 2) * ‖x‖) ^ 2 +
    (1 + Λ / γ) * EnergyGap.deficit V q Λ (trial V Q hQ x)

include hsym heigen

/-- Transfer to the true eigenspace with the energy errors derived above.
The signed form a is only assumed dominated by q, as in the source manuscript. -/
theorem polar_bilinear_transfer (γ : ℝ) (hγ : 0 < γ) (hΛ : 0 ≤ Λ)
    (hgap : ∀ w : V, (w : H) ∈ Eᗮ → (Λ + γ) * ‖w‖ ^ 2 ≤ q w w)
    (ε : ℝ) (hε : 0 ≤ ε) (hε1 : ε < 1)
    (hleak : ‖Gram.leakageOperator E Q‖ ≤ ε)
    (a : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hbound : ∀ u v, |a u v| ≤ M * Real.sqrt (q u u) * Real.sqrt (q v v))
    (x y : U) :
    |a (normalizedTrial b V E Q hQ hpres x) (normalizedTrial b V E Q hQ hpres y) -
      a (trial V Q hQ x) (trial V Q hQ y)| ≤ M *
        (Real.sqrt (polarEnergyBudget V Q hQ q Λ γ ε x) *
            Real.sqrt (q (trial V Q hQ y) (trial V Q hQ y)) +
          Real.sqrt (q (trial V Q hQ x) (trial V Q hQ x)) *
            Real.sqrt (polarEnergyBudget V Q hQ q Λ γ ε y) +
          Real.sqrt (polarEnergyBudget V Q hQ q Λ γ ε x) *
            Real.sqrt (polarEnergyBudget V Q hQ q Λ γ ε y)) := by
  apply BilinearTransfer.transfer_of_energy_le q a M hM hbound
  · exact polar_error_energy_le b V E Q hQ hpres q Λ hsym heigen γ hγ hΛ hgap ε hε hε1 hleak x
  · exact polar_error_energy_le b V E Q hQ hpres q Λ hsym heigen γ hγ hΛ hgap ε hε hε1 hleak y

end Bolza.FormTransfer

namespace Bolza.BilinearTransfer

/-- A nonzero signed scalar form tests domination without assuming positivity of a. -/
def scalarEnergy : ℝ →ₗ[ℝ] ℝ →ₗ[ℝ] ℝ where
  toFun u :=
    { toFun := fun v => u * v
      map_add' := fun v w => mul_add u v w
      map_smul' := fun c v => by simp [mul_left_comm] }
  map_add' u v := by
    apply LinearMap.ext
    intro w
    exact add_mul u v w
  map_smul' c u := by
    apply LinearMap.ext
    intro v
    change (c * u) * v = c * (u * v)
    ring

theorem scalar_signed_domination (u v : ℝ) :
    |(-scalarEnergy) u v| ≤ 1 * Real.sqrt (scalarEnergy u u) * Real.sqrt (scalarEnergy v v) := by
  change |-(u * v)| ≤ 1 * Real.sqrt (u * u) * Real.sqrt (v * v)
  simp only [abs_neg, ← pow_two, Real.sqrt_sq_eq_abs, one_mul, abs_mul]
  exact le_rfl

theorem scalar_signed_transfer (u v u' v' : ℝ) :
    |(-scalarEnergy) u' v' - (-scalarEnergy) u v| ≤
      Real.sqrt ((u' - u) ^ 2) * Real.sqrt (v ^ 2) +
      Real.sqrt (u ^ 2) * Real.sqrt ((v' - v) ^ 2) +
      Real.sqrt ((u' - u) ^ 2) * Real.sqrt ((v' - v) ^ 2) := by
  have h := transfer_of_energy_le scalarEnergy (-scalarEnergy) 1
    zero_le_one scalar_signed_domination u v u' v' ((u' - u) ^ 2) ((v' - v) ^ 2)
    (by change (u' - u) * (u' - u) ≤ (u' - u) ^ 2; rw [pow_two])
    (by change (v' - v) * (v' - v) ≤ (v' - v) ^ 2; rw [pow_two])
  change |-(u' * v') - -(u * v)| ≤
    1 * (Real.sqrt ((u' - u) ^ 2) * Real.sqrt (v * v) +
      Real.sqrt (u * u) * Real.sqrt ((v' - v) ^ 2) +
      Real.sqrt ((u' - u) ^ 2) * Real.sqrt ((v' - v) ^ 2)) at h
  change |-(u' * v') - -(u * v)| ≤ _
  simpa only [one_mul, ← pow_two] using h

end Bolza.BilinearTransfer
