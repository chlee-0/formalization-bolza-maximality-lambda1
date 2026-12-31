/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.NativeDiskTransfer
import Bolza.BolzaSpectralInputDefs

/-! The uniform error budget for the eigenfunction errors of KY.
The disk estimate is applied to the same native L² representatives as
the weak Laplacian error. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.KYBall.ResidualUniformError

open GluedCurve MeasureTheory WPNativeBolzaEvaluation
open scoped InnerProductSpace

variable (G : Geometry)

local notation "μ" => BolzaSpectralInput.nativeVolume G

/-- The integral norm in the disk estimate is the norm of the native L²
class of the same representative. -/
theorem diskL2_eq_norm (v : Space → ℝ) (hv : MemLp v 2 μ) :
    NativeDiskTransfer.nativeL2 G v = ‖hv.toLp v‖ := by
  unfold NativeDiskTransfer.nativeL2
  change Real.sqrt (∫ p, v p ^ 2 ∂μ) = ‖hv.toLp v‖
  rw [← Real.sqrt_sq (norm_nonneg (hv.toLp v)), ← real_inner_self_eq_norm_sq, L2.inner_def]
  apply congrArg Real.sqrt
  apply integral_congr_ae
  filter_upwards [hv.coeFn_toLp] with p hp
  rw [hp, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]

private theorem norm_laplacian_error_le (e φ r : Lp ℝ 2 μ) (lam E R S : ℝ)
    (hφ : ‖φ‖ = 1) (he : ‖e‖ ≤ E) (hr : ‖r‖ ≤ R)
    (hshift : |(3.83888726 : ℝ) - lam| ≤ S) :
    ‖r + (3.83888726 : ℝ) • e + ((3.83888726 : ℝ) - lam) • φ‖ ≤
      R + 3.83888726 * E + S := by
  calc
    _ ≤ ‖r‖ + ‖(3.83888726 : ℝ) • e‖ + ‖((3.83888726 : ℝ) - lam) • φ‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ = ‖r‖ + (3.83888726 : ℝ) * ‖e‖ + |(3.83888726 : ℝ) - lam| := by
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (by norm_num : 0 ≤ (3.83888726 : ℝ)), hφ, mul_one]
    _ ≤ _ := add_le_add (add_le_add hr (mul_le_mul_of_nonneg_left he (by norm_num))) hshift

/-- For the normalized column error, expand its Laplacian at the trial
shift and use the native L² triangle inequality. -/
theorem norm_laplacian_error (e φ r : Lp ℝ 2 μ) (lam : ℝ)
    (hφ : ‖φ‖ = 1) (he : ‖e‖ ≤ 25 / 1000000000) (hr : ‖r‖ ≤ 1 / 10000000)
    (hlamlo : 3.8388872587 ≤ lam) (hlamhi : lam ≤ 3.8388872590) :
    ‖r + (3.83888726 : ℝ) • e + ((3.83888726 : ℝ) - lam) • φ‖ ≤
      (202 / 1000000000 : ℝ) := by
  have hdz : |(3.83888726 : ℝ) - lam| ≤ 2 / 1000000000 := by
    apply abs_le.mpr
    constructor <;> linarith
  exact (norm_laplacian_error_le G e φ r lam _ _ _ hφ he hr hdz).trans (by norm_num)

/-- Supply the uniform budget once the disk bound holds for the native
error representative and its weak Laplacian. -/
theorem uniform_error (v d : Space → ℝ) (hv : MemLp v 2 μ) (hd : MemLp d 2 μ)
    (φ r : Lp ℝ 2 μ) (lam : ℝ) (hφ : ‖φ‖ = 1)
    (he : ‖hv.toLp v‖ ≤ 25 / 1000000000) (hr : ‖r‖ ≤ 1 / 10000000)
    (hlamlo : 3.8388872587 ≤ lam) (hlamhi : lam ≤ 3.8388872590)
    (hΔ : hd.toLp d = r + (3.83888726 : ℝ) • hv.toLp v + ((3.83888726 : ℝ) - lam) • φ)
    (hDisk : sSup (Set.range (fun p => |v p|)) ≤
      (6 / 10) * NativeDiskTransfer.nativeL2 G v + (3 / 10) * NativeDiskTransfer.nativeL2 G d) :
    sSup (Set.range (fun p => |v p|)) < (1 / 10000000 : ℝ) := by
  rw [diskL2_eq_norm G v hv, diskL2_eq_norm G d hd, hΔ] at hDisk
  have hnorm := norm_laplacian_error G (hv.toLp v) φ r lam hφ he hr hlamlo hlamhi
  exact hDisk.trans_lt (by linarith only [he, hnorm])

/-- Testing the weak residual on the eigenfunction controls the shift
error using the same residual norm that controls the mass error. -/
theorem uniform_error_of_projected_residual (v d : Space → ℝ)
    (hv : MemLp v 2 μ) (hd : MemLp d 2 μ)
    (φ r : Lp ℝ 2 μ) (lam : ℝ) (hφ : ‖φ‖ = 1)
    (he : ‖hv.toLp v‖ ≤ 25 / 1000000000) (hr : ‖r‖ ≤ 48 / 1000000000)
    (hProj : (lam - (3.83888726 : ℝ)) * inner ℝ φ (φ + hv.toLp v) = inner ℝ r φ)
    (hΔ : hd.toLp d = r + (3.83888726 : ℝ) • hv.toLp v + ((3.83888726 : ℝ) - lam) • φ)
    (hDisk : sSup (Set.range (fun p => |v p|)) ≤
      (6 / 10) * NativeDiskTransfer.nativeL2 G v + (3 / 10) * NativeDiskTransfer.nativeL2 G d) :
    sSup (Set.range (fun p => |v p|)) < (1 / 10000000 : ℝ) := by
  have hcross : |inner ℝ φ (hv.toLp v)| ≤ 25 / 1000000000 := by
    simpa only [hφ, one_mul] using (abs_real_inner_le_norm φ (hv.toLp v)).trans
      (mul_le_mul_of_nonneg_left he (norm_nonneg φ))
  have hc : (1 / 2 : ℝ) ≤ inner ℝ φ (φ + hv.toLp v) := by
    rw [inner_add_right, real_inner_self_eq_norm_sq, hφ, one_pow]
    linarith only [(abs_le.mp hcross).1]
  have htesting : |lam - (3.83888726 : ℝ)| * inner ℝ φ (φ + hv.toLp v) ≤
      48 / 1000000000 := by
    rw [← abs_of_nonneg (by linarith only [hc] : 0 ≤ inner ℝ φ (φ + hv.toLp v)),
      ← abs_mul, hProj]
    simpa only [hφ, mul_one] using (abs_real_inner_le_norm r φ).trans
      (mul_le_mul_of_nonneg_right hr (norm_nonneg φ))
  have hshift : |(3.83888726 : ℝ) - lam| ≤ 96 / 1000000000 := by
    rw [abs_sub_comm]
    have hk := (mul_le_mul_of_nonneg_left hc (abs_nonneg (lam - 3.83888726))).trans htesting
    linarith only [hk]
  have hnorm : ‖hd.toLp d‖ ≤ (240 / 1000000000 : ℝ) := by
    rw [hΔ]
    exact (norm_laplacian_error_le G (hv.toLp v) φ r lam _ _ _ hφ he hr hshift).trans (by norm_num)
  rw [diskL2_eq_norm G v hv, diskL2_eq_norm G d hd] at hDisk
  exact hDisk.trans_lt (by linarith only [he, hnorm])

end Bolza.KYBall.ResidualUniformError

#print axioms Bolza.KYBall.ResidualUniformError.diskL2_eq_norm
#print axioms Bolza.KYBall.ResidualUniformError.norm_laplacian_error
#print axioms Bolza.KYBall.ResidualUniformError.uniform_error
#print axioms Bolza.KYBall.ResidualUniformError.uniform_error_of_projected_residual
