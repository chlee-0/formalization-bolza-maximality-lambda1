/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.BolzaCoverUniqueness
import Bolza.HolomorphicCoverAction
import Bolza.BolzaSpectralInputDefs
import Bolza.SpectralTrace.EigenRegularityNative
import Bolza.SpectralTrace.NativeSurfaceCellArea
import Bolza.ThinPartConjugatedOperator

/-! The conjugacy of the two native deck groups preserves the first value
and every full weak eigenspace multiplicity on the actual source volumes. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Bolza.SpectralTrace.WitnessSpectralTransport

open GluedCurve
open scoped ContDiff Manifold MatrixGroups UpperHalfPlane
open WPNativeBolzaEvaluation (Geometry)
open ThinPartEmbeddedCollar (Ambient)
open ThinPartAmbientCharts (AnalyticAction LocalDisjoint)
open ThinPartUniformizingAction (nativeSL2 finite_volume)
open ThinPartConjugatedAction (conjugated)

attribute [local instance] T3AxialBaseline.sourcePseudoMetric
  T3AxialBaseline.sourceCharts T3AxialBaseline.sourceManifold

local instance compactCurve : CompactSpace Space := CurveAtlas.topology_model.1
private abbrev coverMetric (G : Geometry) := LocalMaximalityCurveDensityRegularity.cover_isometry
  G.metric G.projection G.localDiffeo G.pullback

/-- The cover comparison identifies both the deck groups and the projections to the glued curve. -/
theorem exists_conjugating_matrix_project (G G' : Geometry) :
    ∃ p : SL(2, ℝ), conjugated G.group (nativeSL2 p) = G'.group ∧
      ∀ z : ℍ, G.projection (nativeSL2 p z) = G'.projection z := by
  let D := BolzaCoverUniqueness.coverDiffeomorph G.projection G'.projection
    (T3NativeWPCover.covering G) (T3NativeWPCover.covering G') (T3NativeWPCover.surjective G)
    (T3NativeWPCover.complex_localDiffeo G) (T3NativeWPCover.complex_localDiffeo G')
  obtain ⟨p, hp⟩ := HolomorphicCoverAction.exists_nativeSL2 D
  let e := BolzaCoverUniqueness.witnessIsometry G G'
  have he : nativeSL2 p = e := IsometryEquiv.ext fun z => (hp z).symm
  refine ⟨p, ?_⟩
  rw [he]
  have hproj (z : ℍ) : G.projection (e z) = G'.projection z :=
    BolzaCoverUniqueness.witnessIsometry_project G G' z
  refine ⟨?_, hproj⟩
  have hinv (z : ℍ) : G'.projection (e⁻¹ z) = G.projection z := by
    rw [← hproj, IsometryEquiv.apply_inv_self]
  apply le_antisymm
  · rintro _ ⟨g, hg, rfl⟩
    change e⁻¹ * g * e ∈ G'.group
    apply BolzaCoverUniqueness.deck_mem G'
    intro z
    rw [IsometryEquiv.mul_apply, IsometryEquiv.mul_apply, hinv,
      BolzaCoverUniqueness.deck_project G ⟨g, hg⟩, hproj]
  · intro g hg
    have hmem : e * g * e⁻¹ ∈ G.group := BolzaCoverUniqueness.conj_mem G G' g hg
    refine ⟨e * g * e⁻¹, hmem, ?_⟩
    change e⁻¹ * (e * g * e⁻¹) * e = g
    simp [mul_assoc]

/-- Holomorphic cover comparison identifies the full deck groups. -/
theorem exists_conjugating_matrix (G G' : Geometry) :
    ∃ p : SL(2, ℝ), conjugated G.group (nativeSL2 p) = G'.group := by
  obtain ⟨p, hgroup, _⟩ := exists_conjugating_matrix_project G G'
  exact ⟨p, hgroup⟩

/-- The two native volumes coincide as measures on the same glued curve. -/
theorem native_volume_eq (G G' : Geometry) :
    BolzaSpectralInput.nativeVolume G = BolzaSpectralInput.nativeVolume G' := by
  change LocalMaximalityCurveDensityTransport.sourceVolume G.metric G.group G.disjoint G.quotient =
    LocalMaximalityCurveDensityTransport.sourceVolume G'.metric G'.group G'.disjoint G'.quotient
  rw [WPNativeBolzaEvaluation.native_area G, WPNativeBolzaEvaluation.native_area G',
    NativeSurfaceCellArea.metric_eq G G']

private theorem ambient_spectral_eq
    (Γ Δ : Subgroup (ℍ ≃ᵢ ℍ)) [CompactSpace (Ambient Γ)] [CompactSpace (Ambient Δ)]
    (hΓ : LocalDisjoint Γ) (hΔ : LocalDisjoint Δ)
    (aΓ : AnalyticAction Γ) (aΔ : AnalyticAction Δ)
    (A : ThinPartAmbientL2.Cover Γ hΓ) (B : ThinPartAmbientL2.Cover Δ hΔ)
    (p : SL(2, ℝ)) (hp : conjugated Γ (nativeSL2 p) = Δ) :
    letI := finite_volume Γ hΓ aΓ
    letI := finite_volume Δ hΔ aΔ
    ThinPartAmbientEigenspaces.firstValue A aΓ = ThinPartAmbientEigenspaces.firstValue B aΔ ∧
      ∀ x : ℝ, Module.finrank ℝ (ThinPartAmbientEigenspaces.eigenspace A aΓ x) =
        Module.finrank ℝ (ThinPartAmbientEigenspaces.eigenspace B aΔ x) := by
  subst Δ
  letI := finite_volume Γ hΓ aΓ
  letI := finite_volume (conjugated Γ (nativeSL2 p)) hΔ aΔ
  exact ⟨ThinPartAmbientEigenspaces.firstValue_conjugated A aΓ p B,
    ThinPartConjugatedOperator.multiplicity_eq Γ p hΓ aΓ A B⟩

/-- Any two actual Bolza witnesses have the same first value and the same
multiplicities for all real eigenvalues of their full weak Laplacians. -/
theorem spectral_eq (G G' : Geometry)
    (A : ThinPartAmbientL2.Cover G.group G.disjoint) (A' : ThinPartAmbientL2.Cover G'.group G'.disjoint) :
    BolzaSpectralInput.lambdaB G A = BolzaSpectralInput.lambdaB G' A' ∧
      ∀ x : ℝ, Module.finrank ℝ (EigenRegularityNative.eigenspaceAt G A x) =
        Module.finrank ℝ (EigenRegularityNative.eigenspaceAt G' A' x) := by
  letI : CompactSpace (Ambient G.group) := G.quotient.symm.compactSpace
  letI : CompactSpace (Ambient G'.group) := G'.quotient.symm.compactSpace
  obtain ⟨p, hp⟩ := exists_conjugating_matrix G G'
  have h := ambient_spectral_eq G.group G'.group G.disjoint G'.disjoint
    (ThinPartIsometryAnalytic.groups_analytic G.group) (ThinPartIsometryAnalytic.groups_analytic G'.group)
    A A' p hp
  refine ⟨h.1, fun x => ?_⟩
  have source_dim (K : Geometry) (C : ThinPartAmbientL2.Cover K.group K.disjoint) :
      Module.finrank ℝ (EigenRegularityNative.eigenspaceAt K C x) =
        Module.finrank ℝ (ThinPartAmbientEigenspaces.eigenspace C
          (ThinPartIsometryAnalytic.groups_analytic K.group) x) := by
    letI := LocalMaximalityModelMetric.bundle (gC := K.metric)
    exact ThinPartSourceOperator.multiplicity_eq K.group K.disjoint
      K.projection K.quotient K.projection_eq K.localDiffeo (coverMetric K) C x
  exact (source_dim G A).trans ((h.2 x).trans (source_dim G' A').symm)

/-- The multiplicity of the actual first eigenspace is independent of the
witness and of the Borel cover used to construct the operator. -/
theorem first_multiplicity_eq (G G' : Geometry)
    (A : ThinPartAmbientL2.Cover G.group G.disjoint) (A' : ThinPartAmbientL2.Cover G'.group G'.disjoint) :
    Module.finrank ℝ (BolzaSpectralInput.eigenspace G A) =
      Module.finrank ℝ (BolzaSpectralInput.eigenspace G' A') := by
  obtain ⟨h, hdim⟩ := spectral_eq G G' A A'
  change Module.finrank ℝ (EigenRegularityNative.eigenspaceAt G A (BolzaSpectralInput.lambdaB G A)) =
    Module.finrank ℝ (EigenRegularityNative.eigenspaceAt G' A' (BolzaSpectralInput.lambdaB G' A'))
  rw [h]
  exact hdim _

#print axioms exists_conjugating_matrix_project
#print axioms exists_conjugating_matrix
#print axioms native_volume_eq
#print axioms spectral_eq
#print axioms first_multiplicity_eq

end Bolza.SpectralTrace.WitnessSpectralTransport
