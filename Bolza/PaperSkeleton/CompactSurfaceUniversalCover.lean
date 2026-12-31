/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import TauCeti.Geometry.Manifold.Riemannian.Covering.Universal
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Compact
import Mathlib.Tactic.FinCases

open Bundle CovariantDerivative Manifold
open TauCeti (SemilocallySimplyConnectedSpace UniversalCover)
open TauCeti.UniversalCover
open scoped ContDiff Manifold

namespace Bolza.PaperSkeleton.CompactSurfaceUniversalCover

noncomputable section

local notation "P" => 𝓘(ℝ, ℝ × ℝ)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M]
    [IsManifold P ∞ M] [T2Space M]
    [LocallyPathConnectedSpace M] [SemilocallySimplyConnectedSpace M]

/-- The induced distance of the pullback of the supplied metric. -/
abbrev coverMetricSpace
    (g : ContMDiffRiemannianMetric P ∞ (ℝ × ℝ) (fun x : M => TangentSpace P x))
    (x₀ : M) : MetricSpace (UniversalCover x₀) := by
  letI : RiemannianBundle (fun z : UniversalCover x₀ => TangentSpace P z) :=
    ⟨(g.universalCover x₀).toRiemannianMetric⟩
  haveI := Manifold.locallyCompact_of_finiteDimensional (M := UniversalCover x₀) P
  haveI := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := P) (n := ∞)
    (F := ℝ × ℝ) (V := fun z : UniversalCover x₀ => TangentSpace P z)
  exact TauCeti.MetricSpace.ofRiemannianMetric P (UniversalCover x₀)

/-- Compactness of the base gives completeness for the pullback distance upstairs. -/
theorem completeSpace_cover [CompactSpace M]
    (g : ContMDiffRiemannianMetric P ∞ (ℝ × ℝ) (fun x : M => TangentSpace P x))
    (x₀ : M) : letI := coverMetricSpace g x₀; CompleteSpace (UniversalCover x₀) := by
  letI : RiemannianBundle (fun x : M => TangentSpace P x) := ⟨g.toRiemannianMetric⟩
  exact g.completeSpace_universalCover x₀
    (TauCeti.Manifold.isGeodesicallyCompleteAt_of_compactSpace (I := P) x₀)

/-- The pullback metric has the same sectional curvature as the supplied metric. -/
theorem hasConstantSectionalCurvature_cover
    (g : ContMDiffRiemannianMetric P ∞ (ℝ × ℝ) (fun x : M => TangentSpace P x))
    (x₀ : M) (k : ℝ)
    (hg : letI : RiemannianBundle (fun x : M => TangentSpace P x) := ⟨g.toRiemannianMetric⟩
      (leviCivitaConnection P M).HasConstantSectionalCurvature
        (isMetricCompatible_leviCivitaConnection P) k) :
    letI : RiemannianBundle (fun z : UniversalCover x₀ => TangentSpace P z) :=
      ⟨(g.universalCover x₀).toRiemannianMetric⟩
    (leviCivitaConnection P (UniversalCover x₀)).HasConstantSectionalCurvature
      (isMetricCompatible_leviCivitaConnection P) k := by
  letI : RiemannianBundle (fun z : UniversalCover x₀ => TangentSpace P z) :=
    ⟨(g.universalCover x₀).toRiemannianMetric⟩
  letI : RiemannianBundle (fun x : M => TangentSpace P x) := ⟨g.toRiemannianMetric⟩
  change (leviCivitaConnection P (UniversalCover x₀)).HasConstantSectionalCurvature
    (isMetricCompatible_leviCivitaConnection P) k
  intro z u v huv
  let D := mfderiv P P (proj : UniversalCover x₀ → M) z
  have hD : Function.Injective D := (isInvertible_mfderiv_proj (I := P) z).injective
  have hpair : D ∘ ![u, v] = ![D u, D v] := by
    funext i
    fin_cases i <;> rfl
  have hlin : LinearIndependent ℝ ![D u, D v] := by
    rw [← hpair]
    exact huv.map' D.toLinearMap (LinearMap.ker_eq_bot.mpr hD)
  exact (g.sectionalCurvature_universalCover z u v).trans (hg (proj z) (D u) (D v) hlin)

end
end Bolza.PaperSkeleton.CompactSurfaceUniversalCover

#print axioms Bolza.PaperSkeleton.CompactSurfaceUniversalCover.completeSpace_cover
#print axioms Bolza.PaperSkeleton.CompactSurfaceUniversalCover.hasConstantSectionalCurvature_cover
