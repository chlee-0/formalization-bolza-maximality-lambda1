/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.R2FMetricTransport.Metric
public import Bolza.R2FMetricTransport.Differential
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Bolza.R2FMetricTransport.Density

open Topology GluedCurve CurveAtlas LocalConformalFrame
open R2FMetricTransport.Base R2FMetricTransport.Metric R2FMetricTransport.Differential
open WPNativeCoverDifferential
open scoped ContDiff Manifold UpperHalfPlane

local notation "R" => 𝓘(ℝ, ℂ)

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
  {Q : OctagonQuotient X} (F : BiholomorphicComparison Q)

/-- The coefficient of `|dz|²` is the squared metric norm of the chart unit. -/
def rho (F : BiholomorphicComparison Q) (i : Bool) (k : Kind)
    (p : FrameRegularity.Patch i k) : ℝ :=
  let u := (coordinates i k p.val p.property).symm 1
  (transportedMetric F).g.inner p.val u u

theorem rho_positive (i : Bool) (k : Kind) (p : FrameRegularity.Patch i k) :
    0 < rho F i k p :=
  (transportedMetric F).g.pos p.val _ ((coordinates i k p.val p.property).symm.map_ne_zero_iff.mpr
    one_ne_zero)

def chartScale (i : Bool) (k : Kind) (z : ℍ)
    (hz : projection F z ∈ (chart i k).source) : ℝ :=
  1 / (‖coordinateDifferential (projection F) i k z hz 1‖ ^ 2 * z.im ^ 2)

private theorem inner_at_projection (i : Bool) (k : Kind) (z : ℍ)
    (hz : projection F z ∈ (chart i k).source) (v w : TangentSpace R (projection F z)) :
    (transportedMetric F).g.inner (projection F z) v w = chartScale F i k z hz *
      inner ℝ (coordinates i k (projection F z) hz v) (coordinates i k (projection F z) hz w) := by
  let E := (ThinPartFermiCovering.complexTangent z).symm.trans
    ((projection_real F z).mfderivToContinuousLinearEquiv (by simp))
  obtain ⟨u, rfl⟩ := E.surjective v
  obtain ⟨s, rfl⟩ := E.surjective w
  let D := coordinateDifferential (projection F) i k z hz
  change (transportedMetric F).g.inner (projection F z)
    (mfderiv R R (projection F) z ((ThinPartFermiCovering.complexTangent z).symm u))
    (mfderiv R R (projection F) z ((ThinPartFermiCovering.complexTangent z).symm s)) =
    chartScale F i k z hz * inner ℝ (D u) (D s)
  rw [transported_pullback, realTangent_inverse, realTangent_inverse]
  change (u.re * s.re + u.im * s.im) / z.im ^ 2 =
    chartScale F i k z hz * inner ℝ (D u) (D s)
  rw [← real_inner_coordinates]
  have hu : D u = D 1 * u := coordinateDifferential_mul F i k z hz u
  have hs : D s = D 1 * s := coordinateDifferential_mul F i k z hz s
  rw [hu, hs, FrameChange.inner_multiply]
  change inner ℝ u s / z.im ^ 2 =
    (1 / (‖D 1‖ ^ 2 * z.im ^ 2)) * (‖D 1‖ ^ 2 * inner ℝ u s)
  have hD : ‖D 1‖ ≠ 0 := norm_ne_zero_iff.mpr (coordinateDifferential_first_ne_zero F i k z hz)
  field_simp [hD, ne_of_gt z.im_pos] <;> ring

theorem rho_at_projection (i : Bool) (k : Kind) (z : ℍ)
    (hz : projection F z ∈ (chart i k).source) :
    rho F i k ⟨projection F z, hz⟩ = chartScale F i k z hz := by
  unfold rho
  rw [inner_at_projection F i k z hz]
  simp only [ContinuousLinearEquiv.apply_symm_apply, real_inner_self_eq_norm_sq,
    norm_one, one_pow, mul_one]

theorem transported_inner_in_chart (i : Bool) (k : Kind) (p : Space)
    (hp : p ∈ (chart i k).source) (v w : TangentSpace R p) :
    (transportedMetric F).g.inner p v w =
      LocalConformalFrame.metric i k p hp (rho F i k ⟨p, hp⟩) v w := by
  obtain ⟨z, rfl⟩ := projection_surjective F p
  rw [metric_apply, rho_at_projection F i k z hp]
  exact inner_at_projection F i k z hp v w

theorem rho_compatible : FrameChange.Compatible (rho F) := by
  intro i j k l p hp hq
  let v := (coordinates i k p hp).symm (1 : ℂ)
  have h := (transported_inner_in_chart F i k p hp v v).symm.trans
    (transported_inner_in_chart F j l p hq v v)
  rw [metric_apply, metric_apply, FrameChange.coordinates_change i j k l p hp hq v] at h
  have hv : coordinates i k p hp v = 1 := (coordinates i k p hp).apply_symm_apply 1
  simpa only [hv, mul_one, real_inner_self_eq_norm_sq, norm_one, one_pow] using h

theorem transported_assembled (p : Space) (v w : TangentSpace R p) :
    (transportedMetric F).g.inner p v w =
      FrameChange.assembledMetric MeasurableFrame.canonicalCover (rho F) p v w := by
  obtain ⟨i, k, hp⟩ := CurveAtlas.cover p
  rw [FrameChange.assembledMetric_in_chart _ _ (rho_compatible F) i k p hp]
  exact transported_inner_in_chart F i k p hp v w

end Bolza.R2FMetricTransport.Density
