/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.CayleyRestriction
import Bolza.ThinPartBisectorMeasure

/-! Circles are null in the actual hyperbolic area measure. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.KYBall.HyperbolicSphereNull

open MeasureTheory Metric Set
open scoped UpperHalfPlane
open ThinPartCayleySchwarz

/-- The hyperbolic circle pulls back to a Euclidean circle in a
larger Cayley disk. Its density does not affect the null set. -/
theorem sphere_volume_zero (z : ℍ) (r : ℝ) : (volume : Measure ℍ) (sphere z r) = 0 := by
  let R := r + 1
  let ρ := Real.tanh (R / 2)
  have hsphere : MeasurableSet (sphere z r) := isClosed_sphere.measurableSet
  have hsub : sphere z r ⊆ ball z R := by
    intro w hw
    rw [mem_ball, mem_sphere.mp hw]
    dsimp [R]
    linarith
  have hcircle : WPDiskVolume.diskMeasure ρ (sphere 0 (Real.tanh (r / 2))) = 0 := by
    unfold WPDiskVolume.diskMeasure
    apply withDensity_absolutelyContinuous _ _
    apply Measure.absolutelyContinuous_of_le Measure.restrict_le_self
    exact Measure.addHaar_sphere (volume : Measure ℂ) 0 (Real.tanh (r / 2))
  have houtside : WPDiskVolume.diskMeasure ρ ((ball (0 : ℂ) ρ)ᶜ) = 0 := by
    unfold WPDiskVolume.diskMeasure
    apply withDensity_absolutelyContinuous _ _
    rw [Measure.restrict_apply (measurableSet_ball.compl), compl_inter_self, measure_empty]
  have hpre : fromDisk z ⁻¹' sphere z r ⊆
      sphere (0 : ℂ) (Real.tanh (r / 2)) ∪ (ball 0 ρ)ᶜ := by
    intro u hu
    by_cases hb : u ∈ ball (0 : ℂ) ρ
    · have hu1 : ‖u‖ < 1 := (mem_ball_zero_iff.mp hb).trans (Real.tanh_lt_one _)
      have hd := toDisk_norm z (fromDisk z u)
      rw [WPDiskEmbedding.toDisk_fromDisk z u hu1, mem_sphere.mp hu] at hd
      exact Or.inl (mem_sphere_zero_iff_norm.mpr hd)
    · exact Or.inr hb
  calc
    (volume : Measure ℍ) (sphere z r) =
        ((volume : Measure ℍ).restrict (ball z R)) (sphere z r) := by
      rw [Measure.restrict_apply hsphere, inter_eq_left.mpr hsub]
    _ = WPDiskVolume.diskMeasure ρ (fromDisk z ⁻¹' sphere z r) := by
      rw [← CayleyRestriction.fromDisk_ball_map z R,
        Measure.map_apply_of_aemeasurable (CayleyRestriction.fromDisk_ball_aemeasurable z R)
          hsphere]
    _ = 0 := measure_mono_null hpre (measure_union_null hcircle houtside)

end Bolza.KYBall.HyperbolicSphereNull

#print axioms Bolza.KYBall.HyperbolicSphereNull.sphere_volume_zero
