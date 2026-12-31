/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Batteries.Tactic.OpenPrivate
import Bolza.KYBall.KYSchwarzianMobius
import Mathlib.Analysis.Normed.Field.Lemmas

/-! The reciprocal chart at infinity has the same weighted pole coefficient as
the affine Schwarzian. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.KYBall.KYCoarseInfinityPole

open Filter Topology
open KYRatioSchwarzian (schwarzian)
open KYSchwarzianMobius (mobius)
open private hasDerivAt_mobius analyticAt_mobius from Bolza.KYBall.KYSchwarzianMobius

theorem weighted_reciprocal {g : ℂ → ℂ} {w : ℂ} (hw : w ≠ 0)
    (hg : AnalyticAt ℂ g w⁻¹) (hgd : deriv g w⁻¹ ≠ 0) :
    w ^ 2 * schwarzian (g ∘ fun v : ℂ => v⁻¹) w =
      (w⁻¹) ^ 2 * schwarzian g w⁻¹ := by
  have hMob : mobius 0 1 1 0 = fun v : ℂ => v⁻¹ := by
    funext v
    simp [mobius, one_div]
  have hDen : (1 : ℂ) * w + 0 ≠ 0 := by simpa only [one_mul, add_zero] using hw
  have hInv : AnalyticAt ℂ (fun v : ℂ => v⁻¹) w := by
    rw [← hMob]
    exact analyticAt_mobius 0 1 1 0 w hDen
  have hDeriv : HasDerivAt (fun v : ℂ => v⁻¹) (-(1 / w ^ 2)) w := by
    simpa only [hMob, zero_mul, one_mul, add_zero, zero_sub, neg_div] using
      hasDerivAt_mobius 0 1 1 0 w hDen
  have hInvD : deriv (fun v : ℂ => v⁻¹) w ≠ 0 := by
    rw [hDeriv.deriv]
    exact neg_ne_zero.mpr (div_ne_zero one_ne_zero (pow_ne_zero _ hw))
  have hSch : schwarzian (fun v : ℂ => v⁻¹) w = 0 := by
    rw [← hMob]
    apply KYSchwarzianMobius.schwarzian_mobius
    · simpa using hw
    · norm_num
  rw [KYSchwarzianComposition.comp hg hInv hgd hInvD, hSch, add_zero, hDeriv.deriv]
  field_simp [hw] <;> ring

/-- Pass the weighted pole limit in the reciprocal chart to the affine
coordinate. The eventual equality identifies the two actual potentials. -/
theorem affine_limit {S T : ℂ → ℂ} {c : ℂ}
    (hT : Tendsto (fun v => v ^ 2 * T v) (𝓝[≠] (0 : ℂ)) (𝓝 c))
    (hEq : ∀ᶠ w in cocompact ℂ, w ^ 2 * S w = (w⁻¹) ^ 2 * T w⁻¹) :
    Tendsto (fun w => w ^ 2 * S w) (cocompact ℂ) (𝓝 c) := by
  have hInv : Tendsto (fun w : ℂ => w⁻¹) (cocompact ℂ) (𝓝 0) :=
    Metric.cobounded_eq_cocompact (α := ℂ) ▸ Filter.tendsto_inv₀_cobounded
  have hNonzero : ∀ᶠ w : ℂ in cocompact ℂ, w⁻¹ ∈ ({0} : Set ℂ)ᶜ := by
    filter_upwards [(isCompact_singleton (x := (0 : ℂ))).compl_mem_cocompact] with w hw
    exact inv_ne_zero (show w ≠ 0 from hw)
  have hInvWithin : Tendsto (fun w : ℂ => w⁻¹) (cocompact ℂ) (𝓝[≠] (0 : ℂ)) := by
    rw [nhdsWithin, tendsto_inf]
    exact ⟨hInv, tendsto_principal.mpr hNonzero⟩
  apply (hT.comp hInvWithin).congr'
  filter_upwards [hEq] with w hw
  exact hw.symm

end Bolza.KYBall.KYCoarseInfinityPole

#print axioms Bolza.KYBall.KYCoarseInfinityPole.weighted_reciprocal
#print axioms Bolza.KYBall.KYCoarseInfinityPole.affine_limit
