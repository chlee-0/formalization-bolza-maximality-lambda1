/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.ThinPartVertexChebyshevExpansion

/-! Ordinary tensor quadrature for the native chamber square. The two
slice extensions can have different Bernstein radii and bounds. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.KYBall.KYNativeZQuadrature

open Set MeasureTheory
open scoped BigOperators
open ThinPartVertexGaussModes (mode rule)
open ThinPartVertexGaussTensor (affine affine_mem quadrature tensorIntegral tensorRule)
open ThinPartVertexJoukowski (map annulus)
open ThinPartVertexContourCoefficients (realCoefficient)

/-- The exact data used by the ordinary Gauss error proof on `[-1,1]`. -/
structure Rule (n : ℕ) where
  nodes : Fin n → ℝ
  weights : Fin n → ℝ
  nodes_mem : ∀ i, nodes i ∈ Icc (-1 : ℝ) 1
  weights_nonneg : ∀ i, 0 ≤ weights i
  weights_sum : ∑ i, weights i = 2
  reflection : Equiv.Perm (Fin n)
  node_reflection : ∀ i, nodes (reflection i) = -nodes i
  weight_reflection : ∀ i, weights (reflection i) = weights i
  two_le : 2 ≤ n
  exact_even : ∀ k < n, (∫ x in (-1 : ℝ)..1, mode (2 * k) x) =
    rule n nodes weights (mode (2 * k))

/-- The slice input uses the image of the radius-`rho` circle under the
affine Joukowski map. Analyticity is on a neighborhood of the closed
annulus, which also supplies the extension on the real slice. -/
structure Slice (f : ℝ → ℝ) (rho M : ℝ) where
  extension : ℂ → ℂ
  real_trace : ∀ x ∈ Icc (0 : ℝ) 1, (extension (x : ℂ)).re = f x
  analytic_pullback : AnalyticOnNhd ℂ (fun z => extension (map 0 1 z)) (annulus rho)
  boundary_bound : ∀ z ∈ Metric.sphere 0 rho, ‖extension (map 0 1 z)‖ ≤ M

/-- The existing ordinary Gauss bound scaled to a unit interval. -/
def sliceError (n : ℕ) (rho M : ℝ) : ℝ :=
  (1 / 2) * ((64 / 15 : ℝ) * M * rho ^ (2 - 2 * (n : ℤ)) / (rho ^ 2 - 1))

theorem slice_error {n : ℕ} (Q : Rule n) (f : ℝ → ℝ) {rho M : ℝ}
    (hr : 1 < rho) (hM : 0 ≤ M) (S : Slice f rho M) :
    |(∫ x in (0 : ℝ)..1, f x) - quadrature 0 1 n Q.nodes Q.weights f| ≤
      sliceError n rho M := by
  let a := realCoefficient (fun z => S.extension (map 0 1 z)) rho
  have hCoeff : ∀ k, |a k| ≤ 2 * M * (rho⁻¹) ^ k :=
    ThinPartVertexContourCoefficients.realCoefficient_bound _ rho M hr hM S.boundary_bound
  have hExpansion (x : ℝ) (hx : x ∈ Icc (-1 : ℝ) 1) :
      f (affine 0 1 x) = ThinPartVertexGaussSeries.series a x := by
    rw [← S.real_trace _ (affine_mem 0 1 x (by norm_num) hx)]
    exact ThinPartVertexChebyshevExpansion.pullback_expansion S.extension 0 1 rho M hr
      S.analytic_pullback S.boundary_bound x hx
  have h := ThinPartVertexGaussSeries.affine_gauss_of_expansion n n Q.nodes Q.weights
    Q.nodes_mem Q.weights_nonneg Q.weights_sum Q.reflection Q.node_reflection Q.weight_reflection
    Q.two_le rho M hr hM a hCoeff Q.exact_even 0 1 (by norm_num) f hExpansion
  simpa only [quadrature, sliceError, affine, sub_zero, zero_add] using h

/-- Combine the two slice bounds for the ordinary tensor rule, with the
order and analytic radius of each coordinate kept independent. -/
theorem square_error (f : ℝ × ℝ → ℝ)
    (hf : ContinuousOn f (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1))
    {nq nt : ℕ} (Q : Rule nq) (T : Rule nt) {rhoq rhot Mq Mt : ℝ}
    (hrq : 1 < rhoq) (hrt : 1 < rhot) (hMq : 0 ≤ Mq) (hMt : 0 ≤ Mt)
    (Sq : ∀ t ∈ Icc (0 : ℝ) 1, Slice (fun q => f (q, t)) rhoq Mq)
    (St : ∀ q ∈ Icc (0 : ℝ) 1, Slice (fun t => f (q, t)) rhot Mt) :
    |tensorIntegral f 0 1 0 1 - tensorRule f 0 1 0 1 nq nt Q.nodes Q.weights T.nodes T.weights| ≤
      sliceError nq rhoq Mq + sliceError nt rhot Mt := by
  have h := ThinPartVertexGaussTensor.tensor_bound f 0 1 0 1 (by norm_num) (by norm_num)
    hf nq nt Q.nodes Q.weights T.nodes T.weights T.nodes_mem T.weights_nonneg T.weights_sum
    (sliceError nq rhoq Mq) (sliceError nt rhot Mt)
    (fun q hq => slice_error T (fun t => f (q, t)) hrt hMt (St q hq))
    (fun i => slice_error Q (fun q => f (q, affine 0 1 (T.nodes i))) hrq hMq
      (Sq _ (affine_mem 0 1 _ (by norm_num) (T.nodes_mem i))))
  simpa only [sub_zero, one_mul, add_comm] using h

end Bolza.KYBall.KYNativeZQuadrature

#print axioms Bolza.KYBall.KYNativeZQuadrature.slice_error
#print axioms Bolza.KYBall.KYNativeZQuadrature.square_error
