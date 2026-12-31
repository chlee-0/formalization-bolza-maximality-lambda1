/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.KleinWallBranchGerms

/-! Rectangular coordinates for a straight Klein wall in an open neighborhood. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Bolza.KYBall.KleinAffineWallBox

open Filter Metric Set Topology
open ThinPartFermi (Plane)

private def normalLinear (a b : ℝ) : Plane →L[ℝ] Plane :=
  (a • ContinuousLinearMap.fst ℝ ℝ ℝ - b • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
    (b • ContinuousLinearMap.fst ℝ ℝ ℝ + a • ContinuousLinearMap.snd ℝ ℝ ℝ)

private theorem normalLinear_apply (a b : ℝ) (q : Plane) :
    normalLinear a b q = (a * q.1 - b * q.2, b * q.1 + a * q.2) := rfl

/-- The first basis vector is the wall normal and the second is tangent. -/
def axes (a b : ℝ) (h : a ≠ 0 ∨ b ≠ 0) : Plane ≃L[ℝ] Plane := by
  let inv : Plane →L[ℝ] Plane := (a ^ 2 + b ^ 2)⁻¹ • normalLinear a (-b)
  have hd : a ^ 2 + b ^ 2 ≠ 0 := by
    rcases h with ha | hb
    · exact (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero ha) (sq_nonneg b)).ne'
    · exact (add_pos_of_nonneg_of_pos (sq_nonneg a) (sq_pos_of_ne_zero hb)).ne'
  refine
    { toLinearEquiv :=
        { toLinearMap := (normalLinear a b).toLinearMap
          invFun := inv
          left_inv := fun q => ?_
          right_inv := fun q => ?_ }
      continuous_toFun := (normalLinear a b).continuous
      continuous_invFun := inv.continuous }
  · change inv (normalLinear a b q) = q
    rw [show inv (normalLinear a b q) =
      (a ^ 2 + b ^ 2)⁻¹ • normalLinear a (-b) (normalLinear a b q) from rfl,
      normalLinear_apply, normalLinear_apply]
    apply Prod.ext <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
      field_simp [hd] <;> ring
  · change normalLinear a b (inv q) = q
    rw [show inv q = (a ^ 2 + b ^ 2)⁻¹ • normalLinear a (-b) q from rfl,
      map_smul, normalLinear_apply, normalLinear_apply]
    apply Prod.ext <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
      field_simp [hd] <;> ring

/-- At a point on the affine wall, the signed wall value is a positive
multiple of the first coordinate of the centered rectangle. -/
theorem value_axes (a b c : ℝ) (h : a ≠ 0 ∨ b ≠ 0)
    {p : Plane} (hp : a * p.1 + b * p.2 + c = 0) (q : Plane) :
    a * (axes a b h q + p).1 + b * (axes a b h q + p).2 + c =
      (a ^ 2 + b ^ 2) * q.1 := by
  change a * (normalLinear a b q + p).1 + b * (normalLinear a b q + p).2 + c = _
  rw [normalLinear_apply]
  simp only [Prod.fst_add, Prod.snd_add]
  linear_combination hp

/-- Both half-rectangles can be kept inside any open neighborhood of
the wall point, in the same coordinate system used for the sign test. -/
theorem exists_box (a b : ℝ) (h : a ≠ 0 ∨ b ≠ 0) {U : Set Plane}
    {p : Plane} (hU : IsOpen U) (hp : p ∈ U) :
    ∃ r : ℝ, 0 < r ∧ (fun q : Plane => axes a b h q + p) ''
      Icc ((-r, -r) : Plane) (r, r) ⊆ U := by
  let φ : Plane → Plane := fun q => axes a b h q + p
  have hφ : Continuous φ := (axes a b h).continuous.add continuous_const
  have h0 : φ 0 = p := by simp [φ]
  have hv : φ ⁻¹' U ∈ 𝓝 (0 : Plane) :=
    (hU.preimage hφ).mem_nhds (show φ 0 ∈ U by rwa [h0])
  obtain ⟨s, hs, hsub⟩ := Metric.mem_nhds_iff.mp hv
  refine ⟨s / 2, half_pos hs, ?_⟩
  rintro _ ⟨q, hq, rfl⟩
  apply hsub
  rw [Metric.mem_ball, Prod.dist_eq]
  change max (dist q.1 0) (dist q.2 0) < s
  simp only [Real.dist_eq, sub_zero, max_lt_iff]
  constructor
  · exact (abs_le.mpr ⟨hq.1.1, hq.2.1⟩).trans_lt (by linarith)
  · exact (abs_le.mpr ⟨hq.1.2, hq.2.2⟩).trans_lt (by linarith)

end Bolza.KYBall.KleinAffineWallBox

#print axioms Bolza.KYBall.KleinAffineWallBox.value_axes
#print axioms Bolza.KYBall.KleinAffineWallBox.exists_box
