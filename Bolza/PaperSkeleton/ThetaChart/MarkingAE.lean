/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.ThetaChart.MarkingSign
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Topology.Compactness.Lindelof

/-! Almost-everywhere differentiability of the actual planar lift. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.ThetaChart.MarkingAE

open MeasureTheory Set
open MarkingSign (LocalBound Near exists_near)
open WPNativeQuadraticPullback (upperExpression)
open scoped NNReal UpperHalfPlane

/-- The intrinsic distance bound gives a Euclidean Lipschitz bound on a
ball about each point of the upper half-plane. -/
theorem exists_lipschitz_ball {k : ℝ} {f : ℍ → ℍ} (hk : 1 ≤ k) (h : LocalBound k f)
    (z : ℍ) : ∃ (r : ℝ) (C : ℝ≥0), 0 < r ∧
      LipschitzOnWith C (upperExpression f) (Metric.ball (z : ℂ) r) := by
  obtain ⟨r, hr, _, hnear⟩ := exists_near hk h z (show k < k + 1 by linarith)
  let c := (f z).im / z.im
  have hc : 0 ≤ c := (div_pos (f z).im_pos z.im_pos).le
  have hκ : 0 ≤ k + 1 := by linarith
  refine ⟨r, ⟨(k + 1) * c, mul_nonneg hκ hc⟩, hr, LipschitzOnWith.of_dist_le_mul ?_⟩
  intro u hu v hv
  rw [Complex.dist_eq, Complex.dist_eq]
  change ‖upperExpression f u - upperExpression f v‖ ≤ ((k + 1) * c) * ‖u - v‖
  simpa only [c, mul_assoc] using (hnear u hu v hv).2

/-- The local distance bound supplies Lipschitz plane charts. A countable
subcover allows Rademacher on the whole open half-plane. -/
theorem ae_differentiableAt_of_localBound {k : ℝ} {f : ℍ → ℍ}
    (hk : 1 ≤ k) (h : LocalBound k f) :
    ∀ᵐ w ∂(volume : Measure ℂ), 0 < w.im → DifferentiableAt ℝ (upperExpression f) w := by
  choose r C hr hL using exists_lipschitz_ball hk h
  let U : ℍ → Set ℂ := fun z => Metric.ball (z : ℂ) (r z)
  obtain ⟨indices, hcover⟩ := eq_open_union_nat U (fun _ => Metric.isOpen_ball)
  have aeBall (n : ℕ) : ∀ᵐ w ∂(volume : Measure ℂ),
      w ∈ U (indices n) → DifferentiableAt ℝ (upperExpression f) w := by
    filter_upwards [(hL (indices n)).ae_differentiableWithinAt_of_mem
      (μ := (volume : Measure ℂ))] with w hw hwU
    exact (hw hwU).differentiableAt (Metric.isOpen_ball.mem_nhds hwU)
  filter_upwards [ae_all_iff.mpr aeBall] with w hw hIm
  have hmem : w ∈ ⋃ z, U z := mem_iUnion.mpr ⟨⟨w, hIm⟩, Metric.mem_ball_self (hr ⟨w, hIm⟩)⟩
  rw [← hcover] at hmem
  obtain ⟨n, hn⟩ := mem_iUnion.mp hmem
  exact hw n hn

end Bolza.PaperSkeleton.ThetaChart.MarkingAE

#print axioms Bolza.PaperSkeleton.ThetaChart.MarkingAE.exists_lipschitz_ball
#print axioms Bolza.PaperSkeleton.ThetaChart.MarkingAE.ae_differentiableAt_of_localBound
