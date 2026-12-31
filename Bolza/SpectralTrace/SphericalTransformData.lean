/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Mathlib.Analysis.Complex.UpperHalfPlane.Measure
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# The normalization of Hejhal's scalar transform

Hejhal I, §3 and Proposition 4.1(ii), (iii), (e), with the orbital normalization
of Proposition 6.3. The argument of the kernel is the squared Euclidean point
separation divided by the product of the heights.
-/

noncomputable section

open MeasureTheory
open scoped UpperHalfPlane

namespace Bolza.SpectralTrace.SphericalTransformData

/-- The actual point-pair argument `|z - w|² / (Im z Im w)`. -/
def pointPairArgument (z w : ℍ) : ℝ :=
  Complex.normSq ((z : ℂ) - (w : ℂ)) / (z.im * w.im)

/-- Hejhal's point-pair kernel. -/
def radialKernel (Φ : ℝ → ℝ) (z w : ℍ) : ℝ :=
  Φ (pointPairArgument z w)

/-- The model power `y^(1/2 + i r)`, using the positive height as its base. -/
def modelPower (r : ℂ) (w : ℍ) : ℂ :=
  (w.im : ℂ) ^ (1 / 2 + Complex.I * r)

def phase (r : ℂ) (t : ℝ) : ℂ :=
  Complex.exp (Complex.I * r * (t : ℂ))

def abelArgument (u t : ℝ) : ℝ :=
  u ^ 2 + 2 * (Real.cosh t - 1)

/-- The real Abel transform `g(t)` in the hyperbolic orbital term. -/
def g (Φ : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ u : ℝ, Φ (abelArgument u t)

/-- The unnormalized Fourier integral, with Hejhal's positive sign. -/
def h (Φ : ℝ → ℝ) (r : ℂ) : ℂ :=
  ∫ t : ℝ, (g Φ t : ℂ) * phase r t

/-- The chart has coordinates `(u,t)` relative to the center `z`.
At `z = i` its inverse reads `t = log y` and `u = x / sqrt y`. -/
def logChart (z : ℍ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (z.re + (z.im * p.1) * Real.exp (p.2 / 2), z.im * Real.exp p.2)

/-- The model integrand in Euclidean coordinates, with the hyperbolic density
already included. Only the restriction to positive height is used. -/
def planarIntegrand (Φ : ℝ → ℝ) (r : ℂ) (z : ℍ) (q : ℝ × ℝ) : ℂ :=
  (q.2 ^ 2)⁻¹ •
    ((Φ (((q.1 - z.re) ^ 2 + (q.2 - z.im) ^ 2) / (z.im * q.2)) : ℂ) *
      (q.2 : ℂ) ^ (1 / 2 + Complex.I * r))

def transformedIntegrand (Φ : ℝ → ℝ) (r : ℂ) (p : ℝ × ℝ) : ℂ :=
  (Φ (abelArgument p.1 p.2) : ℂ) * phase r p.2

end Bolza.SpectralTrace.SphericalTransformData
