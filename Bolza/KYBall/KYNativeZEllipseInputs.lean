/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.KYNativeZQuadrature

/-! Use analytic extensions and bounds on the actual ellipse frontier
as inputs to the KY tensor quadrature. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.KYBall.KYNativeZEllipseInputs

open Complex Set
open ThinPartEllipseDomain (ellipse)
open KYNativeZQuadrature (Slice)

/-- Holomorphy on a neighborhood of the filled ellipse and a norm
bound on its frontier give the annulus conditions of the slice rule. -/
def slice_of_ellipse (f : ℝ → ℝ) (F : ℂ → ℂ) {r M : ℝ} (hr : 1 < r)
    (htrace : ∀ x ∈ Icc (0 : ℝ) 1, (F (x : ℂ)).re = f x)
    (hF : AnalyticOnNhd ℂ F (ellipse 0 1 r))
    (hM : ∀ z ∈ frontier (ellipse 0 1 r), ‖F z‖ ≤ M) : Slice f r M where
  extension := F
  real_trace := htrace
  analytic_pullback := ThinPartVertexJoukowski.pullback_analytic F 0 1 r (by norm_num) hr hF
  boundary_bound z hz := ThinPartVertexJoukowski.outer_bound F 0 1 r M (by norm_num)
    hr hM z (by simpa only [Metric.mem_sphere, dist_zero_right] using hz)

/-- Frontier bounds on the analytic quantities give a common positive
real part for the two translated trial denominators. -/
theorem denominators_pos (x e : ℂ → ℂ) {r X E : ℝ} (hr : 1 < r) (hSum : X + E < 1)
    (hx : AnalyticOnNhd ℂ x (ellipse 0 1 r)) (he : AnalyticOnNhd ℂ e (ellipse 0 1 r))
    (hX : ∀ z ∈ frontier (ellipse 0 1 r), ‖x z‖ ≤ X)
    (hE : ∀ z ∈ frontier (ellipse 0 1 r), ‖e z‖ ≤ E)
    {z : ℂ} (hz : z ∈ ellipse 0 1 r) :
    0 < (1 - x z).re ∧ 0 < (1 + x z - e z).re := by
  have hx₀ := ThinPartEllipseCorrection.frontier_bound x 0 1 r X (by norm_num) hr hx hX z hz
  have he₀ := ThinPartEllipseCorrection.frontier_bound e 0 1 r E (by norm_num) hr he hE z hz
  have hx₁ := abs_le.mp ((abs_re_le_norm (x z)).trans hx₀)
  have he₁ := (re_le_norm (e z)).trans he₀
  have hE₀ : 0 ≤ E := (norm_nonneg (e z)).trans he₀
  simp only [sub_re, add_re, one_re]
  constructor <;> linarith only [hSum, hx₁.1, hx₁.2, he₁, hE₀]

end Bolza.KYBall.KYNativeZEllipseInputs

#print axioms Bolza.KYBall.KYNativeZEllipseInputs.slice_of_ellipse
#print axioms Bolza.KYBall.KYNativeZEllipseInputs.denominators_pos
