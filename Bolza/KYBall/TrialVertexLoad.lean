/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.WeakRadialCutoff

/-! The scalar load survives removal of a shrinking neighborhood of a vertex. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.KYBall.TrialVertexLoad

open Filter MeasureTheory Set
open scoped ContDiff Topology
open WeakRadialCutoff (cutoff)

/-- On a chart with zero mass at the vertex, the punctured scalar test
recovers the integral of every integrable load. -/
theorem tendsto_punctured_load {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (distance load : X → ℝ) (hDist : Measurable distance)
    (hPos : ∀ᵐ x ∂μ, 0 < distance x) (hLoad : Integrable load μ) :
    Tendsto (fun ε : ℝ => ∫ x, load x * (1 - cutoff ε ε (distance x)) ∂μ)
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ x, load x ∂μ)) := by
  apply tendsto_integral_filter_of_dominated_convergence (fun x => ‖load x‖)
  · exact Eventually.of_forall fun ε => hLoad.aestronglyMeasurable.mul
      (aestronglyMeasurable_const.sub
        (((WeakRadialCutoff.cutoff_contDiff ε ε (n := 0)).continuous.measurable.comp
          hDist).aestronglyMeasurable))
  · exact Eventually.of_forall fun ε => ae_of_all μ fun x => by
      obtain ⟨h0, h1⟩ := WeakRadialCutoff.cutoff_mem ε ε (distance x)
      rw [norm_mul, Real.norm_eq_abs (1 - cutoff ε ε (distance x)),
        abs_of_nonneg (sub_nonneg.mpr h1)]
      exact mul_le_of_le_one_right (norm_nonneg _) (sub_le_self _ h0)
  · exact hLoad.norm
  · filter_upwards [hPos] with x hx
    apply tendsto_const_nhds.congr'
    have hsmall : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ε < distance x / 2 :=
      nhdsWithin_le_nhds (eventually_lt_nhds (half_pos hx))
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ)), hsmall] with ε hε hsmall
    have hz := WeakRadialCutoff.cutoff_of_add_le (show 0 < ε from hε)
      (show ε + ε ≤ distance x by linarith)
    simp only [hz, sub_zero, mul_one]

end Bolza.KYBall.TrialVertexLoad

#print axioms Bolza.KYBall.TrialVertexLoad.tendsto_punctured_load
