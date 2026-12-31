/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.SpectralTrace.EllipticOrbitalProjectiveTrace
import Bolza.SpectralTrace.BolzaTriangleGeometryPresentation
import Bolza.ThinPartAmbientCharts
import TauCeti.Analysis.Complex.UpperHalfPlane.PSL.Action

noncomputable section
set_option autoImplicit false

namespace Bolza.SpectralTrace.EllipticOrbitalProjectiveData

open scoped UpperHalfPlane MatrixGroups
open R2AOctagonGenerators.MatrixRelations (project)
open EllipticOrbitalGeometry EllipticOrbitalProjectiveTrace
open BolzaTriangleGeometryNormalizer (orientedGroup)
open BolzaTriangleGeometryMirrors (polygon)
open BolzaTriangleGeometry (nativeProjective_apply)
open BolzaTriangleGeometryPresentation (nativePresentation nativePresentation_apply projectivePresentation)
open ThinPartAmbientCharts (action)

/-- The trace parameter descends through the quotient by the scalar centre. -/
def projectiveAlpha : PSL(2, ℝ) → ℝ :=
  Quotient.lift alpha (fun _ _ h => alpha_eq_of_project_eq (Quotient.sound h))

@[simp] theorem projectiveAlpha_project (A : SL(2, ℝ)) : projectiveAlpha (project A) = alpha A := rfl

theorem projectiveAlpha_lt_one_of_fixed {γ : PSL(2, ℝ)} {p : ℍ}
    (hne : γ ≠ 1) (hp : γ • p = p) : projectiveAlpha γ < 1 := by
  obtain ⟨A, rfl⟩ := QuotientGroup.mk'_surjective (Subgroup.center (SL(2, ℝ))) γ
  exact alpha_lt_one_of_fixed_lift hne ((UpperHalfPlane.pslMk_smul A p).symm.trans hp)

/-- The projective representative of an element in the native oriented triangle group. -/
def projectiveImage : orientedGroup →* PSL(2, ℝ) :=
  polygon.triangleGroup.subtype.comp
    (projectivePresentation.toMonoidHom.comp nativePresentation.symm.toMonoidHom)

theorem projectiveImage_injective : Function.Injective projectiveImage := by
  intro γ δ h
  apply nativePresentation.symm.injective
  apply projectivePresentation.injective
  exact Subtype.ext h

theorem projectiveImage_smul (γ : orientedGroup) (z : ℍ) :
    letI := action orientedGroup
    projectiveImage γ • z = γ • z := by
  letI := action orientedGroup
  change (projectivePresentation (nativePresentation.symm γ) : PSL(2, ℝ)) • z =
    (γ : ℍ ≃ᵢ ℍ) z
  rw [← nativeProjective_apply, ← nativePresentation_apply, nativePresentation.apply_symm_apply]

end Bolza.SpectralTrace.EllipticOrbitalProjectiveData
