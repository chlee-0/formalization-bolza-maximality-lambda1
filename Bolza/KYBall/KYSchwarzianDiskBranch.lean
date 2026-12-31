/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.KYCoarseBranchSchwarzian
import Bolza.ThinPartCayleySchwarz

/-! The actual inverse Cayley chart takes a regular disk branch to a regular
upper-half-plane branch and preserves its Schwarzian. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.KYBall.KYSchwarzianDiskBranch

open Filter Topology
open scoped UpperHalfPlane ComplexConjugate
open KYRatioSchwarzian (schwarzian)
open KYSchwarzianMobius (mobius)
open ThinPartCayleySchwarz (fromDisk fromDisk_coe inverseExpr denominator_ne one_sub_ne)
open private schwarzian_congr from Bolza.KYBall.KYCoarseBranchSchwarzian
open private hasDerivAt_mobius analyticAt_mobius from Bolza.KYBall.KYSchwarzianMobius

/-- A regular disk branch supplies all three local readouts of its Cayley
transport on the same germ. -/
theorem fromDisk_branch (b : ℍ) {g : ℂ → ℂ} {z : ℂ}
    (hg : AnalyticAt ℂ g z) (hd : deriv g z ≠ 0) (hDisk : ‖g z‖ < 1) :
    let L := fun w => (fromDisk b (g w) : ℂ)
    AnalyticAt ℂ L z ∧ deriv L z ≠ 0 ∧ schwarzian L z = schwarzian g z := by
  let M := mobius (-conj (b : ℂ)) (b : ℂ) (-1) 1
  have hDen : (-1 : ℂ) * g z + 1 ≠ 0 := by
    simpa only [neg_mul, one_mul, sub_eq_add_neg, add_comm] using one_sub_ne (g z) hDisk
  have hDet : (-conj (b : ℂ)) * 1 - (b : ℂ) * (-1) ≠ 0 := by
    simpa only [mul_one, mul_neg, sub_eq_add_neg, neg_neg, add_comm] using denominator_ne b b
  have hNear : (fun w => (fromDisk b (g w) : ℂ)) =ᶠ[𝓝 z] M ∘ g := by
    filter_upwards [hg.continuousAt.eventually
      ((isOpen_lt continuous_norm continuous_const).mem_nhds hDisk)] with w hw
    rw [fromDisk_coe b (g w) hw]
    simp only [M, inverseExpr, mobius, Function.comp_apply, neg_mul, one_mul, mul_neg, mul_one,
      mul_comm, sub_eq_add_neg, add_comm]
  have hMa : AnalyticAt ℂ M (g z) := analyticAt_mobius _ _ _ _ _ hDen
  have hMd : deriv M (g z) ≠ 0 := by
    rw [(hasDerivAt_mobius _ _ _ _ _ hDen).deriv]
    exact div_ne_zero hDet (pow_ne_zero _ hDen)
  refine ⟨(hMa.comp hg).congr hNear.symm, ?_, ?_⟩
  · rw [hNear.deriv_eq, (hMa.differentiableAt.hasDerivAt.comp z
        hg.differentiableAt.hasDerivAt).deriv]
    exact mul_ne_zero hMd hd
  · exact (schwarzian_congr hNear).trans (KYSchwarzianMobius.postcompose hg hd hDen hDet)

end Bolza.KYBall.KYSchwarzianDiskBranch

#print axioms Bolza.KYBall.KYSchwarzianDiskBranch.fromDisk_branch
