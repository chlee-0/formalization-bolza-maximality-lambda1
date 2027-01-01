/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.Model.FirstEigenvalue
import Bolza.PaperSkeleton.Model.Uniformization

open Bundle CovariantDerivative Manifold
open scoped ContDiff Manifold

noncomputable section

namespace Bolza.PaperSkeleton.Model

open ThinPartFermi (Plane)

local notation "P" => 𝓘(ℝ, Plane)

/-- A quotient representative with the same first positive classical eigenvalue. -/
theorem exists_surface_firstEigenvalue
    {N : Type} [TopologicalSpace N] [ChartedSpace Plane N] [IsManifold P ∞ N]
    [T2Space N] [CompactSpace N] [ConnectedSpace N]
    (g : ContMDiffRiemannianMetric P ∞ Plane (fun x : N => TangentSpace P x))
    (hg : letI : RiemannianBundle (fun x : N => TangentSpace P x) := ⟨g.toRiemannianMetric⟩
      (leviCivitaConnection P N).HasConstantSectionalCurvature
        (isMetricCompatible_leviCivitaConnection P) (-1))
    (Ω : ∀ x : N, TangentSpace P x →ₗ[ℝ] TangentSpace P x →ₗ[ℝ] ℝ)
    (hc : Continuous (ThinPartSourceOrientation.formEvaluation Ω))
    (ha : ∀ x v, Ω x v v = 0) (hn : ∀ x, Ω x ≠ 0) :
    letI : RiemannianBundle (fun x : N => TangentSpace P x) := ⟨g.toRiemannianMetric⟩
    ∃ X : Surface, Nonempty (TauCeti.RiemannianIsometry P P X.carrier N) ∧
      firstEigenvalue N = lambda1 X := by
  letI : RiemannianBundle (fun x : N => TangentSpace P x) := ⟨g.toRiemannianMetric⟩
  obtain ⟨X, ⟨e⟩⟩ := exists_isometric_surface g hg Ω hc ha hn
  refine ⟨X, ⟨e⟩, ?_⟩
  exact firstEigenvalue_eq_lambda1 X e e.symm
    e.toDiffeomorph.isLocalDiffeomorph e.symm.toDiffeomorph.isLocalDiffeomorph
    e.symm_apply_apply e.apply_symm_apply e.inner_mfderiv e.symm.inner_mfderiv

end Bolza.PaperSkeleton.Model
