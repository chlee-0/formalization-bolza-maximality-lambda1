/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinBalancedCut.ChartDistance
public import Bolza.ThinBalancedCut.ChartWeakIdentity
public import Bolza.ThinPartAmbientChartTests
public import Bolza.ThinPartAmbientSmoothScalar

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.LipschitzNativeH1.ChartEnergy

open Filter MeasureTheory
open ThinPartFermi ThinBalancedCut.ChartDistance ThinBalancedCut.ChartWeakIdentity
open ThinPartWeightedDivergence (weightedArea)
open ThinPartAmbientSmoothScalar (planarGradient planarGradient_pair)
open scoped NNReal UpperHalfPlane

private theorem abs_fderiv_le {f : ℍ → ℝ} {K : ℝ≥0} (hf : LipschitzWith K f)
    (hK : 0 < K) (p v : Plane) (hd : DifferentiableAt ℝ (f ∘ lift 1) p) :
    |fderiv ℝ (f ∘ lift 1) p v| ≤ (K : ℝ) *
      Real.sqrt (ThinPartCollarCylinder.metric 1 p.1 v v) := by
  have hK' : 0 < (K : ℝ) := hK
  let g : ℍ → ℝ := fun z => (K : ℝ)⁻¹ * f z
  have hg : LipschitzWith 1 g := by
    apply LipschitzWith.of_dist_le_mul
    intro z w
    simp only [g, Real.dist_eq, NNReal.coe_one, one_mul, ← mul_sub, abs_mul,
      abs_inv, abs_of_pos hK']
    rw [← div_eq_inv_mul, div_le_iff₀ hK', mul_comm (dist z w)]
    simpa only [Real.dist_eq] using hf.dist_le_mul z w
  have hG : HasFDerivAt (g ∘ lift 1) ((K : ℝ)⁻¹ • fderiv ℝ (f ∘ lift 1) p) p :=
    hd.hasFDerivAt.const_mul (K : ℝ)⁻¹
  have hb := abs_fderiv_lift_le g hg p v hG.differentiableAt
  rw [hG.fderiv, IsSMulApply.smul_apply, smul_eq_mul, abs_mul,
    abs_inv, abs_of_pos hK', ← div_eq_inv_mul, div_le_iff₀ hK'] at hb
  exact hb.trans_eq (mul_comm _ _)

private theorem diagonal_nonneg (p u : Plane) :
    0 ≤ ThinPartCollarCylinder.metric 1 p.1 u u := by
  unfold ThinPartCollarCylinder.metric
  rw [mul_assoc]
  exact add_nonneg (mul_self_nonneg _) (mul_nonneg (sq_nonneg _) (mul_self_nonneg _))

/-- The Fermi squared gradient of a Lipschitz scalar is bounded by the
square of its half-plane Lipschitz constant, for the actual Fermi measure. -/
theorem chart_energy_ae {f : ℍ → ℝ} {K : ℝ≥0} (hf : LipschitzWith K f) (hK : 0 < K) :
    ∀ᵐ p ∂ThinPartAmbientVolume.coordinateVolume,
      ThinPartCollarCylinder.metric 1 p.1
          (planarGradient (f ∘ lift 1) p) (planarGradient (f ∘ lift 1) p) ≤ (K : ℝ) ^ 2 := by
  rw [ThinPartAmbientChartTests.coordinateVolume_weighted, weightedArea]
  apply (withDensity_absolutelyContinuous _ _).ae_le
  have hdiff := ae_differentiableAt_of_ball_lipschitz (f ∘ lift 1) (fun r hr => by
    obtain ⟨C, hC⟩ := lift_lipschitzOn_ball r hr
    exact ⟨K * C, hf.comp_lipschitzOnWith hC⟩)
  filter_upwards [hdiff] with p hp
  let V := planarGradient (f ∘ lift 1) p
  let e := ThinPartCollarCylinder.metric 1 p.1 V V
  have he : 0 ≤ e := diagonal_nonneg p V
  have hb := abs_fderiv_le hf hK p V hp
  rw [← planarGradient_pair (f ∘ lift 1) p V] at hb
  change |e| ≤ (K : ℝ) * Real.sqrt e at hb
  rw [abs_of_nonneg he] at hb
  have hb₂ := (sq_le_sq₀ he (mul_nonneg (NNReal.coe_nonneg K) (Real.sqrt_nonneg e))).mpr hb
  rw [mul_pow, Real.sq_sqrt he] at hb₂
  change e ≤ _
  by_cases he' : 0 < e
  · exact (mul_le_mul_iff_of_pos_right he').mp (by simpa only [pow_two] using hb₂)
  · rw [le_antisymm (le_of_not_gt he') he]
    exact sq_nonneg _

end Bolza.LipschitzNativeH1.ChartEnergy
