/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.CompactSurfaceUniversalCover
import Bolza.PaperSkeleton.ConstantCurvatureIsometry
import Mathlib.Analysis.Complex.UpperHalfPlane.Topology
import Mathlib.Analysis.InnerProductSpace.PiL2
import TauCeti.Analysis.Complex.UpperHalfPlane.Riemannian.HalfSpace
import TauCeti.AlgebraicTopology.UniversalCover.Action

open Bundle CovariantDerivative Function Manifold
open TauCeti (SemilocallySimplyConnectedSpace UniversalCover)
open TauCeti.UniversalCover
open scoped ContDiff Manifold UpperHalfPlane

namespace Bolza.PaperSkeleton.HyperbolicUniversalCover

noncomputable section

local notation "P" => 𝓘(ℝ, ℝ × ℝ)
local notation "C" => 𝓘(ℝ, ℂ)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M]
    [IsManifold P ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
    [LocallyPathConnectedSpace M] [SemilocallySimplyConnectedSpace M]

/-- The given compact curvature −1 metric pulls back to the Poincaré metric. -/
def isometry
    (g : ContMDiffRiemannianMetric P ∞ (ℝ × ℝ) (fun x : M => TangentSpace P x))
    (x₀ : M)
    (hg : letI : RiemannianBundle (fun x : M => TangentSpace P x) := ⟨g.toRiemannianMetric⟩
      (leviCivitaConnection P M).HasConstantSectionalCurvature
        (isMetricCompatible_leviCivitaConnection P) (-1)) :
    letI : RiemannianBundle (fun z : UniversalCover x₀ => TangentSpace P z) :=
      ⟨(g.universalCover x₀).toRiemannianMetric⟩
    TauCeti.RiemannianIsometry C P ℍ (UniversalCover x₀) := by
  letI : RiemannianBundle (fun z : UniversalCover x₀ => TangentSpace P z) :=
    ⟨(g.universalCover x₀).toRiemannianMetric⟩
  let charts : ChartedSpace (ℝ × ℝ) (UniversalCover x₀) := inferInstance
  have smooth : IsManifold P ∞ (UniversalCover x₀) := inferInstance
  letI := CompactSurfaceUniversalCover.coverMetricSpace g x₀
  letI : ChartedSpace (ℝ × ℝ) (UniversalCover x₀) := charts
  letI : IsManifold P ∞ (UniversalCover x₀) := smooth
  letI := CompactSurfaceUniversalCover.completeSpace_cover g x₀
  letI : IsRiemannianManifold P (UniversalCover x₀) := ⟨fun _ _ => rfl⟩
  let p : ℍ := UpperHalfPlane.I
  let q : UniversalCover x₀ := basepointLift x₀
  have hd : Module.finrank ℝ (TangentSpace C p) = Module.finrank ℝ (TangentSpace P q) := by
    change Module.finrank ℝ ℂ = Module.finrank ℝ (ℝ × ℝ)
    simp [Complex.finrank_real_complex, Module.finrank_prod]
  let b := stdOrthonormalBasis ℝ (TangentSpace C p)
  let b' := (stdOrthonormalBasis ℝ (TangentSpace P q)).reindex (finCongr hd.symm)
  let A : TangentSpace C p ≃ₗᵢ[ℝ] TangentSpace P q := b.repr.trans b'.repr.symm
  exact ConstantCurvatureIsometry.ofTangentIsometry TauCeti.UpperHalfPlane.hasConstantSectionalCurvature
    (CompactSurfaceUniversalCover.hasConstantSectionalCurvature_cover g x₀ (-1) hg) A (by norm_num)

/-- A covering of the original compact surface with the native hyperbolic plane upstairs. -/
theorem exists_covering
    (g : ContMDiffRiemannianMetric P ∞ (ℝ × ℝ) (fun x : M => TangentSpace P x))
    (x₀ : M)
    (hg : letI : RiemannianBundle (fun x : M => TangentSpace P x) := ⟨g.toRiemannianMetric⟩
      (leviCivitaConnection P M).HasConstantSectionalCurvature
        (isMetricCompatible_leviCivitaConnection P) (-1)) :
    letI : RiemannianBundle (fun x : M => TangentSpace P x) := ⟨g.toRiemannianMetric⟩
    ∃ pr : ℍ → M, IsCoveringMap pr ∧ Surjective pr ∧ TauCeti.IsLocalRiemannianIsometry C P pr := by
  letI : RiemannianBundle (fun x : M => TangentSpace P x) := ⟨g.toRiemannianMetric⟩
  letI : RiemannianBundle (fun z : UniversalCover x₀ => TangentSpace P z) :=
    ⟨(g.universalCover x₀).toRiemannianMetric⟩
  let e := isometry g x₀ hg
  exact ⟨proj ∘ e,
    (isCoveringMap x₀).comp_homeomorph e.toDiffeomorph.toHomeomorph,
    (proj_surjective_of_preconnectedSpace x₀).comp e.toDiffeomorph.surjective,
    (g.isLocalRiemannianIsometry_universalCoverProj x₀).comp e.isLocalRiemannianIsometry⟩

omit [LocallyPathConnectedSpace M] [SemilocallySimplyConnectedSpace M] in
/-- A closed connected curvature −1 surface has a surjective Poincaré covering.
The local covering topology follows from its manifold charts. -/
theorem exists_covering_of_compact_surface
    (g : ContMDiffRiemannianMetric P ∞ (ℝ × ℝ) (fun x : M => TangentSpace P x))
    (x₀ : M)
    (hg : letI : RiemannianBundle (fun x : M => TangentSpace P x) := ⟨g.toRiemannianMetric⟩
      (leviCivitaConnection P M).HasConstantSectionalCurvature
        (isMetricCompatible_leviCivitaConnection P) (-1)) :
    letI : RiemannianBundle (fun x : M => TangentSpace P x) := ⟨g.toRiemannianMetric⟩
    ∃ pr : ℍ → M, IsCoveringMap pr ∧ Surjective pr ∧ TauCeti.IsLocalRiemannianIsometry C P pr := by
  letI := ModelWithCorners.locallyPathConnectedSpace_of_chartedSpace P M
  letI := ModelWithCorners.semilocallySimplyConnectedSpace P M
  exact exists_covering g x₀ hg

end
end Bolza.PaperSkeleton.HyperbolicUniversalCover

#print axioms Bolza.PaperSkeleton.HyperbolicUniversalCover.isometry
#print axioms Bolza.PaperSkeleton.HyperbolicUniversalCover.exists_covering
#print axioms Bolza.PaperSkeleton.HyperbolicUniversalCover.exists_covering_of_compact_surface
