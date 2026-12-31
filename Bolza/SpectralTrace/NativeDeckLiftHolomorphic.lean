/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.SpectralTrace.BolzaTriangleGeometryDeckAction
public import Bolza.R2EOctagonBelyiSide.OctagonComplex

/-! The geometric deck maps are holomorphic in the marked curve atlas. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.SpectralTrace.NativeDeckLiftHolomorphic

open Set Filter Topology GluedCurve
open scoped UpperHalfPlane ContDiff Manifold
open R2EOctagonBelyiSide.NormalizedMap (Normalization octagonQuotient)
open R2EOctagonBelyiSide.Action (rotation)
open R2EOctagonBelyiSide.OctagonComplex (matrix_action_analytic)
open R2FMetricTransport (geometry)
open R2FMetricTransport.Base (BiholomorphicComparison projection_complex projection_surjective)
open BolzaTriangleGeometryBase (edgeMotion edgeHalfTurn)
open BolzaTriangleGeometryNormalizer (orientedGroup)
open BolzaTriangleGeometryQuotient (deckQuotient octagonDeck deckProjection)
open BolzaTriangleGeometryDeckAction
open ThinPartUniformizingAction (nativeSL2)

local notation "IC" => 𝓘(ℂ)

theorem orientedGroup_holomorphic (g : orientedGroup) :
    ContMDiff IC IC ω (g : ℍ ≃ᵢ ℍ) := by
  have hle : orientedGroup ≤ nativeSL2.range := by
    rw [orientedGroup, Subgroup.closure_le]
    intro k hk
    simp only [mem_insert_iff, mem_singleton_iff] at hk
    rcases hk with rfl | rfl
    · exact ⟨edgeHalfTurn, rfl⟩
    · exact ⟨R2AOctagonGenerators.MatrixBase.R, rfl⟩
  obtain ⟨m, hm⟩ := hle g.property
  rw [← hm]
  exact matrix_action_analytic m

theorem curveDeckAction_holomorphic {N : Normalization}
    (B : BiholomorphicComparison (octagonQuotient N)) (a : deckQuotient) :
    ContMDiff IC IC ω (curveDeckAction B a : Space → Space) := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective octagonDeck a
  intro p
  obtain ⟨z, rfl⟩ := projection_surjective B p
  let v := (projection_complex B z).localInverse
  have hv := (projection_complex B z).contMDiffAt_localInverse
  have ha := ((projection_complex B).contMDiff.comp (orientedGroup_holomorphic g))
    (v ((geometry B).projection z))
  apply (ha.comp ((geometry B).projection z) hv).congr_of_eventuallyEq
  filter_upwards [v.open_source.mem_nhds (projection_complex B z).localInverse_mem_source]
    with y hy
  change curveDeckAction B (deckProjection g) y =
    (geometry B).projection ((g : ℍ ≃ᵢ ℍ) (v y))
  have he : (geometry B).projection (v y) = y := (projection_complex B z).localInverse_right_inv hy
  exact (congrArg (curveDeckAction B (deckProjection g)) he).symm.trans
    (curveDeckAction_projection B g (v y))

end Bolza.SpectralTrace.NativeDeckLiftHolomorphic
