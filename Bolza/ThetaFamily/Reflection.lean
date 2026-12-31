/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.HyperbolicPolygons.Lines
public import Bolza.ThinPartUniformizingAction
import Mathlib.Tactic.LinearCombination

@[expose] public section
noncomputable section

namespace Bolza.ThetaFamily.Reflection

open scoped UpperHalfPlane MatrixGroups
open HyperbolicPolygons.Coordinates HyperbolicPolygons.Lines
open ThinPartUniformizingAction (nativeSL2 nativeSL2_apply)

/-- Reversal in the imaginary axis. -/
def conjugation : ℍ ≃ᵢ ℍ where
  toEquiv :=
    { toFun := fun z => ⟨⟨-z.re, z.im⟩, z.im_pos⟩
      invFun := fun z => ⟨⟨-z.re, z.im⟩, z.im_pos⟩
      left_inv := fun z => UpperHalfPlane.ext (Complex.ext (neg_neg _) rfl)
      right_inv := fun z => UpperHalfPlane.ext (Complex.ext (neg_neg _) rfl) }
  isometry_toFun := Isometry.of_dist_eq fun z w => by
    apply Real.cosh_strictMonoOn.injOn dist_nonneg dist_nonneg
    rw [UpperHalfPlane.cosh_dist', UpperHalfPlane.cosh_dist']
    change ((-z.re - -w.re)^2 + z.im^2 + w.im^2) / (2*z.im*w.im) =
      ((z.re - w.re)^2 + z.im^2 + w.im^2) / (2*z.im*w.im)
    ring

theorem conjugation_coe (z : ℍ) :
    (conjugation z : ℂ) = -star (z : ℂ) := by
  apply Complex.ext
  · change -z.re = (-star (z : ℂ)).re
    simp [Complex.star_def]
  · change z.im = (-star (z : ℂ)).im
    simp [Complex.star_def]

theorem conjugation_involutive : Function.Involutive conjugation := by
  intro z
  exact UpperHalfPlane.ext (Complex.ext (neg_neg _) rfl)

/-- The positive matrix factor of the reflection. The second factor is
conjugation in the imaginary axis. -/
def reflectionMatrix (L : GeodesicLine) : SL(2, ℝ) :=
  ⟨!![L.outward.1, L.outward.2.1 + L.outward.2.2;
      -(L.outward.2.1 - L.outward.2.2), L.outward.1], by
    have h := L.unit
    unfold form at h
    rw [Matrix.det_fin_two]
    change L.outward.1 * L.outward.1 - (L.outward.2.1 + L.outward.2.2) *
      -(L.outward.2.1 - L.outward.2.2) = 1
    linear_combination h⟩

/-- Reflection in the line of the given unit normal. The coordinate identity
in `ReflectionNormal` identifies this with the Minkowski reflection. -/
def reflect (L : GeodesicLine) : ℍ ≃ᵢ ℍ :=
  nativeSL2 (reflectionMatrix L) * conjugation

theorem reflect_mul_conjugation (L : GeodesicLine) :
    reflect L * conjugation = nativeSL2 (reflectionMatrix L) := by
  apply IsometryEquiv.ext
  intro z
  change nativeSL2 (reflectionMatrix L) (conjugation (conjugation z)) = _
  rw [conjugation_involutive]

end Bolza.ThetaFamily.Reflection
