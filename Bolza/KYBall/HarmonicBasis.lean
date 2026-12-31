/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.T3NativeWPUnits

noncomputable section

namespace Bolza.KYBall.HarmonicBasis

open GluedCurve CurveAtlas WPNativeBolzaEvaluation

/-- Common positive WP scale for KY's three raw axes. -/
def scale (G : Geometry) : ℝ := (Real.sqrt (T3NativeWPUnits.weight G))⁻¹

/-- The native source coordinates of the KY unit axis. -/
def coordinates (G : Geometry) (j : Fin 3) : Fin 3 → ℂ :=
  T3NativeWPUnits.normalizedDirection G (Pi.single j 1) 0

/-- The normalized harmonic Beltrami fields, as native tangent endomorphisms. -/
def mu (G : Geometry) (j : Fin 3) : WPNativeBeltramiComplex.fields G.rho :=
  T3QuadraticDictionary.field G (coordinates G j)

/-- Coefficients in the common orthonormal frame selected by the canonical cover. -/
def selected (G : Geometry) (j : Fin 3) : Space → ℂ :=
  BeltramiEnergy.selected MeasurableFrame.canonicalCover (T3QuadraticDictionary.mu G (coordinates G j))

/-- KY's sum of the squared pointwise norms of the three unit axes. -/
def S (G : Geometry) (p : Space) : ℝ := ∑ i : Fin 3, ‖selected G i p‖ ^ 2

/-- The Beltrami coefficient of a real KY direction. -/
def directionCoefficient (G : Geometry) (ξ : Fin 3 → ℝ) (p : Space) : ℂ :=
  ∑ i : Fin 3, (ξ i : ℂ) * selected G i p

theorem coordinates_apply (G : Geometry) (i j : Fin 3) :
    coordinates G j i = if i = j then (scale G : ℂ) * (T3Corrector.dt j : ℂ) else 0 := by
  by_cases h : i = j
  · subst i
    simp [coordinates, T3NativeWPUnits.normalizedDirection, T3QuadraticDictionary.direction,
      scale, Pi.single_apply, Complex.ofReal_inv]
  · simp [coordinates, T3NativeWPUnits.normalizedDirection, T3QuadraticDictionary.direction,
      scale, Pi.single_apply, Complex.ofReal_inv, h]

theorem local_axis (G : Geometry) (j : Fin 3) (side : Bool) (k : Kind)
    (p : FrameRegularity.Patch side k) :
    T3QuadraticDictionary.mu G (coordinates G j) side k p =
      (scale G : ℂ) * (T3Corrector.dt j : ℂ) * QuadraticDifferential.beltrami j G.rho side k p := by
  rw [T3QuadraticDictionary.mu_expansion]
  classical
  simp only [coordinates_apply, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]

end Bolza.KYBall.HarmonicBasis
