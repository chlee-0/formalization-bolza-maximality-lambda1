/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.SpectralTrace.OrientedTriangleDomainAction
import Bolza.SpectralTrace.SigmaExclusionVolume
import Mathlib.LinearAlgebra.UnitaryGroup

/-! Continuous representatives of twisted modes are equivariant everywhere. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.SpectralTrace.SigmaExclusionEquivariance

open MeasureTheory
open BolzaTriangleGeometryNormalizer (orientedGroup)
open ThinPartAmbientCharts (action)
open scoped UpperHalfPlane Matrix BigOperators

private theorem continuous_mulVec (A : Matrix (Fin 3) (Fin 3) ℂ)
    {u : ℍ → Fin 3 → ℂ} (hu : Continuous u) :
    Continuous (fun w => A *ᵥ u w) := by
  apply continuous_pi
  intro i
  change Continuous (fun w : ℍ => ∑ j, A i j * u w j)
  exact continuous_finsetSum _ (fun j _ => continuous_const.mul ((continuous_apply j).comp hu))

/-- For a continuous vector, almost-everywhere equivariance under a fixed motion
implies pointwise equivariance. -/
theorem pointwise_equivariance
    (χ : orientedGroup →* Matrix.unitaryGroup (Fin 3) ℂ)
    (u : ℍ → Fin 3 → ℂ) (hu : Continuous u) (γ : orientedGroup) :
    letI := action orientedGroup
    ((fun z => u (γ • z)) =ᵐ[volume] fun z => (χ γ).val *ᵥ u z) →
    ∀ z, u (γ • z) = (χ γ).val *ᵥ u z := by
  letI := action orientedGroup
  letI := SigmaExclusionVolume.hyperbolicVolume_isOpenPosMeasure
  intro hae z
  have hleft : Continuous (fun w : ℍ => u (γ • w)) :=
    hu.comp (γ : ℍ ≃ᵢ ℍ).continuous
  exact congrFun ((hleft.ae_eq_iff_eq volume (continuous_mulVec (χ γ).val hu)).mp hae) z

end Bolza.SpectralTrace.SigmaExclusionEquivariance
