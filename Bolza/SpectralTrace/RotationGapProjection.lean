/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.SpectralTrace.FirstEigenspace.Deck
import Bolza.SpectralTrace.NativeSectorEquivarianceIntertwiner
import Bolza.SpectralTrace.RhoLiftBase
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-! Projection onto a full native eigenspace preserves the rotation action. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Bolza.SpectralTrace.RotationGapProjection

open Bundle GluedCurve MeasureTheory
open scoped ENNReal InnerProductSpace Manifold UpperHalfPlane
open R2FMetricTransport (geometry)
open SigmaLiftBase (markedComparison)
open EigenRegularityNative (eigenspaceAt nativeVolume)
open FirstEigenspace.Deck (pullback pullback_mem_eigenspace)
open BolzaTriangleGeometryQuotient (deckQuotient)
open BolzaTriangleGeometryDeckAction (curveDeckAction)
open NativeOctahedralRowsRepresentation (rho)
open BolzaTriangleGeometryIndex (reduceDeck)
open NativeSectorEquivarianceIntertwiner (intertwinerSpan)

attribute [local instance] T3AxialBaseline.sourcePseudoMetric
  T3AxialBaseline.sourceCharts T3AxialBaseline.sourceManifold

local instance rotationGapProjectionCompact : CompactSpace Space := CurveAtlas.topology_model.1

local notation "B" => markedComparison
private abbrev G := geometry markedComparison
local notation "L" => Lp ℝ 2 (nativeVolume G)
local notation "U" => pullback B
local notation "Tρ" => RhoLiftBase.Intertwiner B

variable (A : ThinPartAmbientL2.Cover G.group G.disjoint) (nu : ℝ)
local notation "Eig" => eigenspaceAt G A nu

private theorem pullback_inner (d : deckQuotient) (x y : L) :
    inner ℝ (U d x) (U d y) = inner ℝ x y := by
  let F : L →ₗᵢ[ℝ] L := Lp.compMeasurePreservingₗᵢ (E := ℝ) (p := 2) ℝ
    (curveDeckAction B d⁻¹) (NativeDeckLiftVolume.deck_measurePreserving B d⁻¹)
  exact F.inner_map_map x y

private theorem pullback_mem_orthogonal (d : deckQuotient) {x : L} (hx : x ∈ Eigᗮ) :
    U d x ∈ Eigᗮ := by
  apply ((Eig).mem_orthogonal _).mpr
  intro y hy
  calc
    inner ℝ y (U d x) = inner ℝ (U d (U d⁻¹ y)) (U d x) := by
      rw [Representation.self_inv_apply]
    _ = inner ℝ (U d⁻¹ y) x := pullback_inner d _ _
    _ = 0 := ((Eig).mem_orthogonal _).mp hx _ (pullback_mem_eigenspace B A _ nu y hy)

private theorem project_pullback [(Eig).HasOrthogonalProjection] (d : deckQuotient) (x : L) :
    (Eig).starProjection (U d x) = U d ((Eig).starProjection x) := by
  apply (Eig).eq_starProjection_of_mem_orthogonal
  · exact pullback_mem_eigenspace B A d nu _ ((Eig).starProjection_apply_mem x)
  · rw [← map_sub]
    exact pullback_mem_orthogonal A nu d ((Eig).sub_starProjection_mem_orthogonal x)

private def projectIntertwiner [(Eig).HasOrthogonalProjection] (T : Tρ) : Tρ where
  toLinearMap := (Eig).starProjection.toLinearMap.comp T.toLinearMap
  isIntertwining' d := by
    apply LinearMap.ext
    intro v
    have hv : T (((rho B).comp reduceDeck) d v) = U d (T v) :=
      DFunLike.congr_fun (T.isIntertwining' d) v
    change (Eig).starProjection (T (((rho B).comp reduceDeck) d v)) =
      U d ((Eig).starProjection (T v))
    rw [hv, project_pullback A nu]

/-- If no nonzero rotation intertwiner lands in an eigenspace, that eigenspace
is orthogonal to the entire algebraic rotation isotypic subspace. -/
theorem orthogonal_of_no_intertwiner
    (h : ∀ T : Tρ, (∀ v, T v ∈ Eig) → T = 0)
    {x : L} (hx : x ∈ intertwinerSpan ((rho B).comp reduceDeck) U) : x ∈ Eigᗮ := by
  letI := LocalMaximalityModelMetric.bundle (gC := G.metric)
  let hg := LocalMaximalityCurveDensityRegularity.cover_isometry
    G.metric G.projection G.localDiffeo G.pullback
  letI eigenspaceFinite : FiniteDimensional ℝ Eig :=
    ThinPartSourceOperator.compact_eigenspace_finite G.group G.disjoint G.projection
      G.quotient G.projection_eq G.localDiffeo hg A nu
  have hk : intertwinerSpan ((rho B).comp reduceDeck) U ≤ LinearMap.ker (Eig).starProjection.toLinearMap := by
    change (⨆ T : Tρ, LinearMap.range T.toLinearMap) ≤ _
    apply iSup_le
    intro T y hy
    obtain ⟨v, rfl⟩ := hy
    have ht := h (projectIntertwiner A nu T) (fun v => (Eig).starProjection_apply_mem (T v))
    apply LinearMap.mem_ker.mpr
    change projectIntertwiner A nu T v = 0
    rw [ht] <;> rfl
  have hz : (Eig).starProjection x = 0 := LinearMap.mem_ker.mp (hk hx)
  simpa only [hz, sub_zero] using (Eig).sub_starProjection_mem_orthogonal x

end Bolza.SpectralTrace.RotationGapProjection
