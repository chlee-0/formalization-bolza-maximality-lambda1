/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.BolzaFN.C7Theta.SlitQuadraticSegment
import Bolza.PaperSkeleton.BolzaFN.C7Theta.SlitRadialGap

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BolzaFN.C7Theta.SlitPolarOutside

open Complex Metric Set
open SlitQuadraticSegment (angle angle_normSq radius_mul_angle)
open SlitRadialGap (gap gap_nonneg radius radius_ge_one radius_gap gap_radius radius_continuous)

abbrev UnitDirection := sphere (0 : ℂ) 1

def exterior : Set ℂ := {w | 1 ≤ ‖w‖}

private theorem exterior_ne_zero (w : exterior) : w.val ≠ 0 :=
  norm_pos_iff.mp (zero_lt_one.trans_le w.property)

private theorem norm_angle (w : exterior) : ‖angle w.val‖ = 1 := by
  have hn : ‖angle w.val‖ ^ 2 = 1 :=
    (normSq_eq_norm_sq _).symm.trans (angle_normSq (exterior_ne_zero w))
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa only [one_pow] using hn)

private def polar (w : exterior) : UnitDirection × Ici (0 : ℝ) :=
  (⟨angle w.val, mem_sphere_zero_iff_norm.mpr (norm_angle w)⟩,
    ⟨gap ‖w.val‖, gap_nonneg w.property⟩)

private def point (p : UnitDirection × Ici (0 : ℝ)) : ℂ := (radius p.2.val : ℂ) * p.1.val

private theorem point_norm (p : UnitDirection × Ici (0 : ℝ)) : ‖point p‖ = radius p.2.val := by
  have hr : 0 ≤ radius p.2.val := zero_le_one.trans (radius_ge_one p.2.property)
  rw [point, norm_mul, norm_real, Real.norm_eq_abs, abs_of_nonneg hr,
    mem_sphere_zero_iff_norm.mp p.1.property, mul_one]

private def fromPolar (p : UnitDirection × Ici (0 : ℝ)) : exterior :=
  ⟨point p, (radius_ge_one p.2.property).trans_eq (point_norm p).symm⟩

private theorem polar_fromPolar (p : UnitDirection × Ici (0 : ℝ)) : polar (fromPolar p) = p := by
  apply Prod.ext
  · apply Subtype.ext
    change angle (point p) = p.1.val
    have hr : (radius p.2.val : ℂ) ≠ 0 :=
      ofReal_ne_zero.mpr (zero_lt_one.trans_le (radius_ge_one p.2.property)).ne'
    rw [angle, point_norm, point, mul_comm, mul_div_cancel_right₀ _ hr]
  · apply Subtype.ext
    change gap ‖point p‖ = p.2.val
    rw [point_norm, gap_radius p.2.property]

private theorem fromPolar_polar (w : exterior) : fromPolar (polar w) = w := by
  apply Subtype.ext
  change (radius (gap ‖w.val‖) : ℂ) * angle w.val = w.val
  rw [radius_gap w.property]
  exact radius_mul_angle (exterior_ne_zero w)

private theorem polar_continuous : Continuous polar := by
  have hn : Continuous (fun w : exterior => ‖w.val‖) := continuous_subtypeVal.norm
  have hz (w : exterior) : ‖w.val‖ ≠ 0 := norm_ne_zero_iff.mpr (exterior_ne_zero w)
  have ha : Continuous (fun w : exterior => angle w.val) :=
    continuous_subtypeVal.div (Complex.continuous_ofReal.comp hn) (fun w => ofReal_ne_zero.mpr (hz w))
  have hg : Continuous (fun w : exterior => gap ‖w.val‖) := hn.sub (hn.inv₀ hz)
  exact (ha.subtype_mk _).prodMk (hg.subtype_mk _)

private theorem fromPolar_continuous : Continuous fromPolar := by
  have ht : Continuous (fun p : UnitDirection × Ici (0 : ℝ) => p.2.val) :=
    continuous_subtypeVal.comp continuous_snd
  have hu : Continuous (fun p : UnitDirection × Ici (0 : ℝ) => p.1.val) :=
    continuous_subtypeVal.comp continuous_fst
  exact ((Complex.continuous_ofReal.comp (radius_continuous.comp ht)).mul hu).subtype_mk _

/-- The closed exterior of the unit circle has the angle and the
nonnegative radial gap as its product coordinates. -/
def polarChart : exterior ≃ₜ (UnitDirection × Ici (0 : ℝ)) where
  toFun := polar
  invFun := fromPolar
  left_inv := fromPolar_polar
  right_inv := polar_fromPolar
  continuous_toFun := polar_continuous
  continuous_invFun := fromPolar_continuous

theorem polarChart_angle (w : exterior) : (polarChart w).1.val = angle w.val := rfl

theorem polarChart_gap (w : exterior) : (polarChart w).2.val = gap ‖w.val‖ := rfl

end Bolza.PaperSkeleton.BolzaFN.C7Theta.SlitPolarOutside
