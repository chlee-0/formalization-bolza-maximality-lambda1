/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.KleinResidualInvariantJets
import Bolza.KYBall.KleinResidualWedgeMoments

/-! Separate the radial power from the angular moment in the exact residual certificate. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

namespace Bolza.KYBall.KleinResidualInvariantMoments

open Set MeasureTheory
open ThinPartFermi (Plane)
open KleinResidualWedgeMoments (wedge integral_Ioo_pow)
open KleinResidualInvariantJets (radial angular)

private def wedgePoint (x : Plane) : Plane := (x.1, x.1 * x.2)

private def matrix (x : Plane) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1, 0; x.2, x.1]

private def differential (x : Plane) : Plane →L[ℝ] Plane :=
  (Matrix.toLin (Module.Basis.finTwoProd ℝ) (Module.Basis.finTwoProd ℝ) (matrix x)).toContinuousLinearMap

private theorem wedgePoint_hasFDerivAt (x : Plane) : HasFDerivAt wedgePoint (differential x) x := by
  have hr := hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := x)
  have ht := hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := x)
  have h := hr.prodMk (hr.mul ht)
  change HasFDerivAt wedgePoint _ x at h
  convert h using 1
  apply ContinuousLinearMap.ext
  intro v
  change (Matrix.toLin (Module.Basis.finTwoProd ℝ) (Module.Basis.finTwoProd ℝ) (matrix x)) v = _
  rw [matrix, Matrix.toLin_finTwoProd_apply]
  apply Prod.ext <;> simp [smul_eq_mul] <;> ring

private theorem determinant (x : Plane) : LinearMap.det (differential x).toLinearMap = x.1 := by
  change LinearMap.det (Matrix.toLin (Module.Basis.finTwoProd ℝ) (Module.Basis.finTwoProd ℝ)
    (matrix x)) = _
  rw [LinearMap.det_toLin]
  simp [matrix, Matrix.det_fin_two]

private theorem wedgePoint_bijOn {k : ℝ} (hk : 0 < k) :
    BijOn wedgePoint (Ioo 0 1 ×ˢ Ioo 0 k) (wedge k) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    exact ⟨mul_pos hx.1.1 hx.2.1,
      by
        change x.1 * x.2 < k * x.1
        simpa only [mul_comm] using mul_lt_mul_of_pos_left hx.2.2 hx.1.1, hx.1.2⟩
  · intro x hx y hy he
    change (x.1, x.1 * x.2) = (y.1, y.1 * y.2) at he
    have h₁ := congrArg (fun p : Plane => p.1) he
    have h₂ := congrArg (fun p : Plane => p.2) he
    dsimp only at h₁ h₂
    rw [← h₁] at h₂
    exact Prod.ext h₁ ((mul_right_inj' hx.1.1.ne').mp h₂)
  · intro p hp
    have hp₁ : 0 < p.1 := (mul_pos_iff_of_pos_left hk).mp (hp.1.trans hp.2.1)
    refine ⟨(p.1, p.2 / p.1), ⟨⟨hp₁, hp.2.2⟩, div_pos hp.1 hp₁, ?_⟩, ?_⟩
    · exact (div_lt_iff₀ hp₁).mpr hp.2.1
    · change (p.1, p.1 * (p.2 / p.1)) = (p.1, p.2)
      refine Prod.ext rfl ?_
      change p.1 * (p.2 / p.1) = p.2
      field_simp [hp₁.ne']

private theorem radial_wedgePoint (p : Plane) :
    radial (wedgePoint p) = p.1 ^ 2 * (1 + p.2 ^ 2) := by
  unfold radial OctagonResidualTrial.radiusSq wedgePoint
  dsimp only
  ring

private theorem angular_wedgePoint (p : Plane) :
    angular (wedgePoint p) = p.1 ^ 8 * (p.2 ^ 2 * (1 - p.2 ^ 2) ^ 2) := by
  unfold angular OctagonResidualTrial.omega wedgePoint
  dsimp only
  ring

theorem invariant_moment {k : ℝ} (hk : 0 < k) (i j : ℕ) :
    (∫ p in wedge k, radial p ^ i * angular p ^ j) =
      (∫ t in Ioo 0 k, (1 + t ^ 2) ^ i * t ^ (2 * j) * (1 - t ^ 2) ^ (2 * j)) /
        ((2 : ℝ) * i + 8 * j + 2) := by
  let R : Set Plane := Ioo 0 1 ×ˢ Ioo 0 k
  let f (p : Plane) := radial p ^ i * angular p ^ j
  let w (t : ℝ) := (1 + t ^ 2) ^ i * t ^ (2 * j) * (1 - t ^ 2) ^ (2 * j)
  have hB := wedgePoint_bijOn hk
  have hM : MeasurableSet R := measurableSet_Ioo.prod measurableSet_Ioo
  have hC := integral_image_eq_integral_abs_det_fderiv_smul
    ((volume : Measure ℝ).prod volume) hM
    (fun p _ => (wedgePoint_hasFDerivAt p).hasFDerivWithinAt) hB.injOn f
  change (∫ p in wedge k, f p ∂((volume : Measure ℝ).prod volume)) = _
  rw [← hB.image_eq, hC]
  calc
    (∫ p in R, |LinearMap.det (differential p).toLinearMap| • f (wedgePoint p)) =
        ∫ p in R, p.1 ^ (2 * i + 8 * j + 1) * w p.2 := by
      apply setIntegral_congr_fun hM
      intro p hp
      change |LinearMap.det (differential p).toLinearMap| • f (wedgePoint p) =
        p.1 ^ (2 * i + 8 * j + 1) * w p.2
      rw [determinant, abs_of_pos hp.1.1]
      simp only [f, w, smul_eq_mul, radial_wedgePoint, angular_wedgePoint, mul_pow,
        ← pow_mul, pow_add, pow_one]
      ring
    _ = (∫ u in Ioo (0 : ℝ) 1, u ^ (2 * i + 8 * j + 1)) * ∫ t in Ioo 0 k, w t := by
      exact setIntegral_prod_mul (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
        (fun u => u ^ (2 * i + 8 * j + 1)) w (Ioo 0 1) (Ioo 0 k)
    _ = _ := by
      rw [integral_Ioo_pow zero_le_one, one_pow, one_div, div_eq_mul_inv]
      push_cast
      ring

end Bolza.KYBall.KleinResidualInvariantMoments

#print axioms Bolza.KYBall.KleinResidualInvariantMoments.invariant_moment
