/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BolzaFN.C7Theta.AxisGeometry
public import Bolza.R2TriangleMap.SectorInterior
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BolzaFN.C7Theta.AxisBoundary

open Metric Set
open scoped UpperHalfPlane
open AxisGeometry (axisLine axis_eq_vertical systole_eq_log)
open WPNativeBolzaEvaluation (systole)
open R2AOctagonGenerators.MatrixBase (u)
open R2EOctagonBelyiSide.Action (pTriangle)
open R2EOctagonBelyiSide.CompactBisectors (modulusSq modulusSq_eq u_pos vertical_re vertical_im)
open R2EOctagonBelyiSide.SectorMirrorGluing (boundary)
open R2TriangleMap.HalfSector (positiveHalf ClosedDisk)
open R2TriangleMap.SectorInterior (triangleCoordinate triangleCoordinate_positive)

private theorem axis_re_zero (t : ℝ) : (axisLine t).re = 0 := by
  rw [axis_eq_vertical, vertical_re]

private theorem axis_modulusSq (t : ℝ) : modulusSq (axisLine t) = Real.exp t ^ 2 := by
  rw [modulusSq_eq, axis_eq_vertical, vertical_re, vertical_im]
  ring

/-- The segment from the octagon center to the side midpoint lies on the
imaginary-axis edge of the actual doubled triangle. -/
theorem half_axis_mem_positiveHalf {t : ℝ} (ht : t ∈ Icc 0 (systole / 2)) :
    axisLine t ∈ positiveHalf := by
  have hlow : 1 ≤ Real.exp t := by
    simpa only [Real.exp_zero] using Real.exp_le_exp.mpr ht.1
  have hhalf : systole / 2 = Real.log u := by rw [systole_eq_log] <;> ring
  have hupp : Real.exp t ≤ u := by
    simpa only [Real.exp_log u_pos] using Real.exp_le_exp.mpr (ht.2.trans_eq hhalf)
  have hsq : 1 ≤ Real.exp t ^ 2 := by
    simpa only [one_pow] using (sq_le_sq₀ zero_le_one (Real.exp_pos t).le).mpr hlow
  have hangle : 0 ≤ Real.sqrt 2 - 1 :=
    sub_nonneg.mpr (Real.le_sqrt_of_sq_le (by norm_num : (1 : ℝ) ^ 2 ≤ 2))
  change (|2 * (axisLine t).re| ≤ (Real.sqrt 2 - 1) * (modulusSq (axisLine t) - 1) ∧
    modulusSq (axisLine t) ≤ u ^ 2) ∧ 0 ≤ (axisLine t).re
  rw [axis_re_zero, axis_modulusSq, mul_zero, abs_zero]
  exact ⟨⟨mul_nonneg hangle (sub_nonneg.mpr hsq),
    (sq_le_sq₀ (Real.exp_pos t).le u_pos.le).mpr hupp⟩, le_rfl⟩

/-- The supplied disk coordinate maps the whole half-axis to its
boundary circle before the three marked values are normalized. -/
theorem triangle_coordinate_half_axis (e : positiveHalf ≃ₜ ClosedDisk)
    (he : ∀ z : positiveHalf, (e z : ℂ) ∈ sphere (0 : ℂ) 1 ↔
      (z : ℍ).re = 0 ∨ boundary (z : ℍ)) {t : ℝ} (ht : t ∈ Icc 0 (systole / 2)) :
    ∃ w ∈ sphere (0 : ℂ) 1,
      triangleCoordinate e he (pTriangle (axisLine t)) = (w : OnePoint ℂ) := by
  let z : positiveHalf := ⟨axisLine t, half_axis_mem_positiveHalf ht⟩
  exact ⟨(e z : ℂ), (he z).mpr (Or.inl (axis_re_zero t)), triangleCoordinate_positive e he z⟩

end Bolza.PaperSkeleton.BolzaFN.C7Theta.AxisBoundary
