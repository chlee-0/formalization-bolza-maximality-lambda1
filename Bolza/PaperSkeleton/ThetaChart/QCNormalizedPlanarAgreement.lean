/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Batteries.Tactic.OpenPrivate
import Bolza.PaperSkeleton.ThetaChart.QCPlanarDomains
import Mathlib.Analysis.Normed.Field.Lemmas

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.ThetaChart.QCNormalizedPlanarAgreement

open Filter Set
open scoped Topology
open private closure_lower from Bolza.PaperSkeleton.ThetaChart.QCPlanarDomains

/-- A projective relation between two normalized plane homeomorphisms
gives equality on the lower half-plane. Properness removes the projective
denominator at infinity and the two finite normalizations fix the affine map. -/
theorem eqOn_lower_of_projective (f g : ℂ ≃ₜ ℂ)
    (hf₀ : f 0 = 0) (hf₁ : f 1 = 1) (hg₀ : g 0 = 0) (hg₁ : g 1 = 1)
    {a b c d : ℂ} (hDet : a * d - b * c ≠ 0)
    (hCross : EqOn (fun w => f w * (c * g w + d))
      (fun w => a * g w + b) {w : ℂ | w.im < 0}) :
    EqOn f g {w : ℂ | w.im < 0} := by
  let ray (t : ℝ) := -((t : ℂ) * Complex.I)
  have hPos : ∀ᶠ t : ℝ in atTop, 0 < t := eventually_gt_atTop 0
  have hRay : Tendsto ray atTop (cocompact ℂ) := by
    rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
    refine (tendsto_id : Tendsto (fun t : ℝ => t) atTop atTop).congr' ?_
    filter_upwards [hPos] with t ht
    simp [ray, Real.norm_eq_abs, abs_of_pos ht]
  have hLower : ∀ᶠ t : ℝ in atTop, (ray t).im < 0 := by
    filter_upwards [hPos] with t ht
    simpa [ray] using ht
  have hEscape (e : ℂ ≃ₜ ℂ) : Tendsto e (cocompact ℂ) (cocompact ℂ) :=
    hasBasis_cocompact.tendsto_right_iff.mpr fun K hK =>
      (e.isCompact_preimage.mpr hK).compl_mem_cocompact
  have hF := (hEscape f).comp hRay
  have hG := (hEscape g).comp hRay
  have hInv : Tendsto (fun w : ℂ => w⁻¹) (cocompact ℂ) (𝓝 0) :=
    Metric.cobounded_eq_cocompact (α := ℂ) ▸ Filter.tendsto_inv₀_cobounded
  have hFinv := hInv.comp hF
  have hGinv := hInv.comp hG
  have hA : Tendsto (fun t => a * (f (ray t))⁻¹) atTop (𝓝 (a * 0)) :=
    tendsto_const_nhds.mul hFinv
  have hB : Tendsto (fun t => b * ((f (ray t))⁻¹ * (g (ray t))⁻¹)) atTop (𝓝 (b * (0 * 0))) :=
    tendsto_const_nhds.mul (hFinv.mul hGinv)
  have hL : Tendsto (fun t => c + d * (g (ray t))⁻¹) atTop (𝓝 c) := by
    have hD : Tendsto (fun t => d * (g (ray t))⁻¹) atTop (𝓝 (d * 0)) :=
      tendsto_const_nhds.mul hGinv
    have h := (tendsto_const_nhds :
      Tendsto (fun _ : ℝ => c) atTop (𝓝 c)).add hD
    simpa using h
  have hR : Tendsto (fun t => a * (f (ray t))⁻¹ + b * ((f (ray t))⁻¹ * (g (ray t))⁻¹))
      atTop (𝓝 0) := by
    simpa using hA.add hB
  have hNZ : ∀ᶠ w : ℂ in cocompact ℂ, w ≠ 0 :=
    (isCompact_singleton (x := (0 : ℂ))).compl_mem_cocompact
  have hEq : (fun t => a * (f (ray t))⁻¹ + b * ((f (ray t))⁻¹ * (g (ray t))⁻¹)) =ᶠ[atTop]
      fun t => c + d * (g (ray t))⁻¹ := by
    filter_upwards [hF.eventually hNZ, hG.eventually hNZ, hLower] with t hf hg ht
    have he := @hCross (ray t) ht
    change f (ray t) * (c * g (ray t) + d) = a * g (ray t) + b at he
    field_simp [show f (ray t) ≠ 0 from hf, show g (ray t) ≠ 0 from hg]
    linear_combination -he
  have hc : c = 0 := tendsto_nhds_unique hL (hR.congr' hEq)
  have hClosed : EqOn (fun w => f w * (c * g w + d))
      (fun w => a * g w + b) {w : ℂ | w.im ≤ 0} := by
    rw [← closure_lower]
    exact closure_minimal hCross
      (isClosed_eq (f.continuous.mul ((continuous_const.mul g.continuous).add continuous_const))
        ((continuous_const.mul g.continuous).add continuous_const))
  have hb : b = 0 := by
    have h := @hClosed 0 (show (0 : ℂ).im ≤ 0 by norm_num)
    simpa [hf₀, hg₀] using h.symm
  have ha : a = d := by
    have h := @hClosed 1 (show (1 : ℂ).im ≤ 0 by norm_num)
    simpa [hf₁, hg₁, hc, hb] using h.symm
  have hd : d ≠ 0 := by
    intro hd
    exact hDet (by simp [hc, hd])
  intro w hw
  apply mul_right_cancel₀ hd
  simpa [hc, hb, ha, mul_comm d] using hCross hw

set_option pp.fullNames true in
#print axioms eqOn_lower_of_projective

end Bolza.PaperSkeleton.ThetaChart.QCNormalizedPlanarAgreement
