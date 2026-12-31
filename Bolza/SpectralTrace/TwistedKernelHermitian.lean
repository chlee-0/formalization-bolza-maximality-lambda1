/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.SpectralTrace.TwistedKernel
public import Mathlib.Topology.MetricSpace.IsometricSMul

/-! Hejhal I, p. 347, (4.4), by inversion of the summation index. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.SpectralTrace.TwistedKernelHermitian

open Bolza.SpectralTrace.TwistedKernel

variable {Γ X ι : Type*} [Group Γ] [MetricSpace X] [MulAction Γ X]
  [Fintype ι] [DecidableEq ι]

private theorem star_summand [IsIsometricSMul Γ X]
    (χ : Γ →* Matrix.unitaryGroup ι ℂ) (φ : ℝ → ℂ)
    (hreal : ∀ t, star (φ t) = φ t) (z w : X) (γ : Γ) :
    star (summand χ φ z w γ) = summand χ φ w z γ⁻¹ := by
  have hd : dist z (γ • w) = dist w (γ⁻¹ • z) := by
    calc
      _ = dist (γ⁻¹ • z) (γ⁻¹ • (γ • w)) := (dist_smul γ⁻¹ z (γ • w)).symm
      _ = _ := by rw [inv_smul_smul, dist_comm]
  unfold summand
  rw [star_smul, hreal, hd, map_inv, Matrix.UnitaryGroup.inv_val]

/-- A real-valued radial profile gives a Hermitian kernel. -/
theorem hermitian [IsIsometricSMul Γ X] [ProperSpace X] [ProperlyDiscontinuousSMul Γ X]
    (χ : Γ →* Matrix.unitaryGroup ι ℂ) (φ : ℝ → ℂ) (hφ : HasCompactSupport φ)
    (hreal : ∀ t, star (φ t) = φ t) (z w : X) :
    (kernel χ φ z w).conjTranspose = kernel χ φ w z := by
  let adjoint : Matrix ι ι ℂ →+ Matrix ι ι ℂ :=
    (starAddEquiv : Matrix ι ι ℂ ≃+ Matrix ι ι ℂ).toAddMonoidHom
  change adjoint (∑ᶠ γ : Γ, summand χ φ z w γ) = ∑ᶠ γ : Γ, summand χ φ w z γ
  rw [adjoint.map_finsum (summand_finiteSupport χ φ hφ z w)]
  exact finsum_eq_of_bijective (Equiv.inv Γ) (Equiv.inv Γ).bijective
    (star_summand χ φ hreal z w)

end Bolza.SpectralTrace.TwistedKernelHermitian
