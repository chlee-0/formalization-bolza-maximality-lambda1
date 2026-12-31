/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThetaFamily.ReflectionNormal

@[expose] public section
noncomputable section

namespace Bolza.ThetaFamily.ReflectionProducts

open scoped UpperHalfPlane MatrixGroups
open HyperbolicPolygons.Lines
open ThetaFamily.Reflection ThetaFamily.ReflectionNormal
open ThinPartUniformizingAction (nativeSL2)

/-- The opposite order also has a positive representative. -/
theorem conjugation_mul_reflect (L : GeodesicLine) :
    conjugation * reflect L = nativeSL2 (reflectionMatrix L)⁻¹ := by
  rw [nativeSL2.map_inv, ← reflect_mul_conjugation]
  symm
  apply inv_eq_of_mul_eq_one_right
  apply IsometryEquiv.ext
  intro z
  change reflect L (conjugation (conjugation (reflect L z))) = z
  rw [conjugation_involutive, reflect_involutive]

/-- The product of two line reflections is in the actual native image. -/
theorem reflect_mul_reflect (L M : GeodesicLine) :
    reflect L * reflect M = nativeSL2 (reflectionMatrix L * (reflectionMatrix M)⁻¹) := by
  rw [nativeSL2.map_mul, ← reflect_mul_conjugation, ← conjugation_mul_reflect]
  apply IsometryEquiv.ext
  intro z
  change reflect L (reflect M z) = reflect L (conjugation (conjugation (reflect M z)))
  rw [conjugation_involutive]

end Bolza.ThetaFamily.ReflectionProducts
