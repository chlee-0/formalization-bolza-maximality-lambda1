/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.EquivariantTrial
import Bolza.ThinPartVertexNamedTrial
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! The real integrands for the unit-square chart, including the factor of 96.
Identification with the native forms requires a separate change of variables.
-/

noncomputable section
set_option autoImplicit false

namespace Bolza.KYBall.TrialCertificate.ChartIntegrands

open MeasureTheory
open scoped BigOperators

private def gnomonicNormSq (p q : ℝ) : ℝ := 1 + p ^ 2 + q ^ 2

/-- In gnomonic coordinates `p = X/Z`, `q = Y/Z`, Lean's coordinate
order in `SphereGeneratorAction.coordinates` is `(Z, X, Y)`. -/
def component (i : Fin 3) (p q : ℝ) : ℝ :=
  let s := Real.sqrt (gnomonicNormSq p q)
  let v : Octahedral.Triple := ![1 / s, p / s, q / s]
  ∑ j : Fin 16, ThinPartVertexNamedTrial.realCoef j *
    EquivariantTrial.basis (ThinPartVertexNamedTrial.a j) (ThinPartVertexNamedTrial.b j)
      (ThinPartVertexNamedTrial.c j) (ThinPartVertexNamedTrial.d j) v i

/-- Stereographic projection from the pole opposite the triangle. -/
def stereo (p q : ℝ) : ℂ :=
  ((p : ℂ) + Complex.I * (q : ℂ)) / (1 + (Real.sqrt (gnomonicNormSq p q) : ℂ))

private def roundJacobian (r t : ℝ) : ℝ :=
  let N := gnomonicNormSq r (r * t)
  r / (N * Real.sqrt N)

/-- The pullback of the curvature −1 area density to stereographic
coordinates for a developing coordinate satisfying `ζ² = g(z)`.
The change of variables uses this expression off the branch point. -/
def density (g : ℂ → ℂ) (z : ℂ) : ℝ :=
  ‖deriv g z‖ ^ 2 / (‖g z‖ * (1 - ‖g z‖) ^ 2)

/-- The mass integrand pulled back to `p = r`, `q = r*t`. The value
at `r = 0` can be replaced almost everywhere by the analytic extension
obtained by cancelling `r` against `‖g z‖`. -/
def mass (g : ℂ → ℂ) (r t : ℝ) : ℝ :=
  let z := stereo r (r * t)
  96 * roundJacobian r t * ((1 + ‖z‖ ^ 2) ^ 2 / 4) * density g z *
    (∑ i : Fin 3, component i r (r * t) ^ 2)

/-- The round Dirichlet density, using the inverse gnomonic metric and
conformal invariance in two dimensions. Derivatives precede `p = r, q = r*t`. -/
def energy (r t : ℝ) : ℝ :=
  let p := r
  let q := r * t
  96 * roundJacobian r t * gnomonicNormSq p q *
    (∑ i : Fin 3,
      let dp := deriv (fun x => component i x q) p
      let dq := deriv (component i p) q
      dp ^ 2 + dq ^ 2 + (p * dp + q * dq) ^ 2)

/-- The iterated Lebesgue integral over the unit square. -/
def squareIntegral (f : ℝ → ℝ → ℝ) : ℝ :=
  ∫ r in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1, f r t

end Bolza.KYBall.TrialCertificate.ChartIntegrands
