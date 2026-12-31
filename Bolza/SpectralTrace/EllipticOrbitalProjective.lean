/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.SpectralTrace.EllipticOrbital
import Bolza.SpectralTrace.EllipticOrbitalProjectiveData
import Mathlib.Tactic.Linarith

noncomputable section
set_option autoImplicit false

namespace Bolza.SpectralTrace.EllipticOrbitalProjective

open MeasureTheory Set
open scoped UpperHalfPlane MatrixGroups
open AbelDistanceSupport EllipticOrbital EllipticOrbitalGeometry EllipticOrbitalProjectiveData
open BolzaTriangleGeometryNormalizer (orientedGroup)
open ThinPartAmbientCharts (action)

theorem elliptic_orbital_psl {g : ℝ → ℝ} {M : ℝ} (hM : 0 < M)
    (he : g.Even) (hg : ContDiff ℝ 2 g) (hs : ∀ x, M < |x| → g x = 0)
    (γ : PSL(2, ℝ)) (p : ℍ) (hp : γ • p = p) (hγ : projectiveAlpha γ < 1) :
    Integrable (fun z : ℍ => distanceProfile g (dist z (γ • z))) ∧
      (∫ z : ℍ, distanceProfile g (dist z (γ • z))) =
        ((∫ x in Ioi (0 : ℝ), g x * (Real.cosh (x / 2) / (Real.cosh x - projectiveAlpha γ)) : ℝ) : ℂ) := by
  obtain ⟨A, rfl⟩ := QuotientGroup.mk'_surjective (Subgroup.center (SL(2, ℝ))) γ
  change alpha A < 1 at hγ
  have hA : |trace A| < 2 := by
    rw [← sq_lt_sq₀ (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 2), sq_abs]
    unfold alpha at hγ
    linarith
  have hmove (z : ℍ) : R2AOctagonGenerators.MatrixRelations.project A • z = A • z :=
    UpperHalfPlane.pslMk_smul A z
  rw [hmove] at hp
  simpa only [projectiveAlpha_project, hmove] using elliptic_orbital hM he hg hs A p hp hA

theorem elliptic_orbital_oriented {g : ℝ → ℝ} {M : ℝ} (hM : 0 < M)
    (he : g.Even) (hg : ContDiff ℝ 2 g) (hs : ∀ x, M < |x| → g x = 0)
    (γ : orientedGroup) (p : ℍ) (hγ : γ ≠ 1) :
    letI := action orientedGroup
    γ • p = p →
    Integrable (fun z : ℍ => distanceProfile g (dist z (γ • z))) ∧
      (∫ z : ℍ, distanceProfile g (dist z (γ • z))) =
        ((∫ x in Ioi (0 : ℝ), g x *
          (Real.cosh (x / 2) / (Real.cosh x - projectiveAlpha (projectiveImage γ))) : ℝ) : ℂ) := by
  letI := action orientedGroup
  intro hp
  have hne : projectiveImage γ ≠ 1 := fun h =>
    hγ (projectiveImage_injective (h.trans (map_one projectiveImage).symm))
  have hf := (projectiveImage_smul γ p).trans hp
  have h := elliptic_orbital_psl hM he hg hs (projectiveImage γ) p hf
    (projectiveAlpha_lt_one_of_fixed hne hf)
  simpa only [projectiveImage_smul] using h

end Bolza.SpectralTrace.EllipticOrbitalProjective
