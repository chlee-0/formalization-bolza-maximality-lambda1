/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.IntegratedChart.LengthFiniteEnergy
import Bolza.HyperbolicPants.Area

/-! The exact area of the two ruled hexagons, with the same
`2 * ω` weight as the trial integrals in the folded comparison. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.IntegratedChart.TrialPhysical.Area

open MeasureTheory Set
open scoped BigOperators ENNReal UpperHalfPlane
open HyperbolicPolygons.Area (region)
open HyperbolicPolygons.AreaComplete (hexagon_area_eq_pi)
open LengthMap (HalfLengths openSq op_sq op_open sq_compact ω_pos)
open LengthMap.Program (om Jl)

private theorem hexagon_area_squares (H : HalfLengths) :
    (∑ s, ∫ x in openSq, HalfLengths.ω s x * H.J s x) = Real.pi := by
  let a (s : Option (Fin 3)) (x : ℝ × ℝ) := HalfLengths.ω s x * H.J s x
  have ha (s) : IntegrableOn (a s) openSq :=
    IntegrableOn.mono_set
      (ContinuousOn.integrableOn_compact sq_compact
        ((HalfLengths.ω_continuous s).continuousOn.mul (H.J_continuousOn s))) op_sq
  have hn (s) : 0 ≤ᵐ[volume.restrict openSq] a s :=
    (ae_restrict_iff' op_open.measurableSet).mpr
      (ae_of_all _ fun _ hx => (mul_pos (ω_pos s hx) (H.J_pos s (op_sq hx))).le)
  have h := H.lintegral_region (fun _ => (1 : ℝ≥0∞))
  simp only [lintegral_const, Measure.restrict_apply_univ, one_mul, mul_one] at h
  change (volume : Measure ℍ) (region H.native) =
    ∑ s, ∫⁻ x in openSq, ENNReal.ofReal (a s x) at h
  have hsum : (volume : Measure ℍ) (region H.native) =
      ENNReal.ofReal (∑ s, ∫ x in openSq, a s x) := by
    rw [h, ENNReal.ofReal_sum_of_nonneg fun s _ => integral_nonneg_of_ae (hn s)]
    exact Finset.sum_congr rfl fun s _ => (ofReal_integral_eq_lintegral_ofReal (ha s) (hn s)).symm
  have htotal : 0 ≤ ∑ s, ∫ x in openSq, a s x :=
    Finset.sum_nonneg fun s _ => integral_nonneg_of_ae (hn s)
  rw [← hexagon_area_eq_pi H.native, hsum, ENNReal.toReal_ofReal htotal]

/-- The four-square area used by the exact trial bound equals the
folded-pants area `2π`. The factor two counts the reflected hexagon. -/
theorem square_area_eq_two_pi (H : HalfLengths) :
    (∑ s, ∫ x in openSq, 2 * om s x * Jl H.len s x) = 2 * Real.pi := by
  rw [← hexagon_area_squares H, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  have hw : om s = HalfLengths.ω s := by cases s <;> rfl
  simp_rw [hw, H.prog_Jl, mul_assoc]
  exact integral_const_mul _ _

end Bolza.PaperSkeleton.IntegratedChart.TrialPhysical.Area
