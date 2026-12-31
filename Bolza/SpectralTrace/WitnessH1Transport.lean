/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.HLineMinMax
import Bolza.SpectralTrace.WitnessSpectralTransport

/-! Scalar H¹ transport along the native cover comparison on the same glued curve. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Bolza.SpectralTrace.WitnessH1Transport

open GluedCurve MeasureTheory
open scoped ContDiff Manifold MatrixGroups UpperHalfPlane
open WPNativeBolzaEvaluation (Geometry)
open ThinPartEmbeddedCollar (Ambient ambientProjection)
open ThinPartAmbientCharts (AnalyticAction LocalDisjoint)
open ThinPartUniformizingAction (nativeSL2)
open ThinPartConjugatedAction (conjugated quotientHomeomorph)
open ThinPartAmbientScalarH1 (ScalarH1 value)
open ThinPartAmbientResolvent (dirichlet)
open KYBall

attribute [local instance] T3AxialBaseline.sourcePseudoMetric
  T3AxialBaseline.sourceCharts T3AxialBaseline.sourceManifold

private abbrev coverMetric (G : Geometry) := LocalMaximalityCurveDensityRegularity.cover_isometry
  G.metric G.projection G.localDiffeo G.pullback

private abbrev analytic (Γ : Subgroup (ℍ ≃ᵢ ℍ)) := ThinPartIsometryAnalytic.groups_analytic Γ

private theorem quotient_transfer
    (Γ Δ : Subgroup (ℍ ≃ᵢ ℍ)) (hΓ : LocalDisjoint Γ) (hΔ : LocalDisjoint Δ)
    (A : ThinPartAmbientL2.Cover Γ hΓ) (B : ThinPartAmbientL2.Cover Δ hΔ)
    (p : SL(2, ℝ)) (hp : conjugated Γ (nativeSL2 p) = Δ)
    (e : Ambient Γ ≃ₜ Space) (e' : Ambient Δ ≃ₜ Space)
    (hproject : ∀ z : ℍ, e (ambientProjection Γ (nativeSL2 p z)) = e' (ambientProjection Δ z)) :
    ∃ (Q : Ambient Δ ≃ₜ Ambient Γ)
      (L : ScalarH1 A (analytic Γ) ≃ₗ[ℝ] ScalarH1 B (analytic Δ)),
        MeasurePreserving Q (ThinPartAmbientVolume.metricVolume Δ hΔ)
          (ThinPartAmbientVolume.metricVolume Γ hΓ) ∧
        (∀ q, e (Q q) = e' q) ∧
        (∀ u, ∀ᵐ q ∂ThinPartAmbientVolume.metricVolume Δ hΔ,
          value B (analytic Δ) (L u) q = value A (analytic Γ) u (Q q)) ∧
        (∀ u v, dirichlet B (analytic Δ) (L u) (L v) = dirichlet A (analytic Γ) u v) := by
  subst Δ
  let Q := quotientHomeomorph Γ (nativeSL2 p)
  let L := ThinPartConjugatedH1.h1LinearEquiv Γ p hΓ (analytic Γ) A B
  refine ⟨Q, L, ThinPartConjugatedGeometry.forward_measurePreserving Γ p hΓ (analytic Γ), ?_, ?_, ?_⟩
  · intro q
    obtain ⟨z, rfl⟩ := Quotient.mk_surjective q
    exact hproject z
  · intro u
    exact ThinPartConjugatedTests.scalarPull_ae Γ p hΓ (analytic Γ) (value A (analytic Γ) u)
  · intro u v
    exact ThinPartConjugatedOperator.pull_dirichlet Γ p hΓ (analytic Γ) A B u v

private abbrev sourceEquiv (G : Geometry) (A : ThinPartAmbientL2.Cover G.group G.disjoint) :
    Reference.H1 G A ≃ₗ[ℝ] ScalarH1 A (analytic G.group) := by
  letI := LocalMaximalityModelMetric.bundle (gC := G.metric)
  exact ThinPartSourceH1.h1Equiv G.group G.disjoint G.projection G.quotient
    G.projection_eq G.localDiffeo (coverMetric G) A

private theorem source_value_ae (G : Geometry) (A : ThinPartAmbientL2.Cover G.group G.disjoint)
    (u : Reference.H1 G A) :
    ∀ᵐ q ∂ThinPartAmbientVolume.metricVolume G.group G.disjoint,
      value A (analytic G.group) (sourceEquiv G A u) q = Reference.value G A u (G.quotient q) := by
  letI := LocalMaximalityModelMetric.bundle (gC := G.metric)
  exact ThinPartSourceVolume.scalarPull_ae G.group G.disjoint G.projection G.quotient
    G.projection_eq G.localDiffeo (coverMetric G) (Reference.value G A u)

private theorem source_energy (G : Geometry) (A : ThinPartAmbientL2.Cover G.group G.disjoint)
    (u v : Reference.H1 G A) :
    Reference.energy G A u v = dirichlet A (analytic G.group) (sourceEquiv G A u) (sourceEquiv G A v) := by
  letI := LocalMaximalityModelMetric.bundle (gC := G.metric)
  rw [KYBall.HLineMinMax.energy_eq_dirichlet G A]
  exact ThinPartSourceOperator.dirichlet_pull G.group G.disjoint G.projection G.quotient
    G.projection_eq G.localDiffeo (coverMetric G) A u v

/-- The full native H¹ spaces agree by a linear equivalence that preserves the
Dirichlet pairing and the scalar functions on the underlying glued curve. -/
theorem exists_h1_equiv (G G' : Geometry)
    (A : ThinPartAmbientL2.Cover G.group G.disjoint) (B : ThinPartAmbientL2.Cover G'.group G'.disjoint) :
    ∃ E : Reference.H1 G A ≃ₗ[ℝ] Reference.H1 G' B,
      (∀ u, (fun x => Reference.value G' B (E u) x) =ᵐ[BolzaSpectralInput.nativeVolume G']
        fun x => Reference.value G A u x) ∧
      (∀ u v, Reference.energy G' B (E u) (E v) = Reference.energy G A u v) := by
  obtain ⟨p, hp, hproject⟩ := WitnessSpectralTransport.exists_conjugating_matrix_project G G'
  obtain ⟨Q, L, hmp, hQ, hL, hD⟩ := quotient_transfer G.group G'.group G.disjoint G'.disjoint
    A B p hp G.quotient G'.quotient fun z => by
      rw [G.projection_eq, G'.projection_eq, hproject]
  let S := sourceEquiv G A
  let S' := sourceEquiv G' B
  let E := (S.trans L).trans S'.symm
  have hE (u) : S' (E u) = L (S u) := S'.apply_symm_apply _
  refine ⟨E, ?_, ?_⟩
  · intro u
    letI := LocalMaximalityModelMetric.bundle (gC := G'.metric)
    have hg' := ThinPartSourceVolume.inverse_measurePreserving G'.group G'.disjoint G'.projection G'.quotient
      G'.projection_eq G'.localDiffeo (coverMetric G')
    have hq : ∀ᵐ q ∂ThinPartAmbientVolume.metricVolume G'.group G'.disjoint,
        Reference.value G' B (E u) (G'.quotient q) = Reference.value G A u (G'.quotient q) := by
      filter_upwards [hL (S u), hmp.quasiMeasurePreserving.ae (source_value_ae G A u),
        source_value_ae G' B (E u)] with q hLq hSq hS'q
      rw [← hE u] at hLq
      rw [hQ q] at hSq
      exact hS'q.symm.trans (hLq.trans hSq)
    filter_upwards [hg'.quasiMeasurePreserving.ae hq] with x hx
    simpa only [Homeomorph.apply_symm_apply] using hx
  · intro u v
    rw [source_energy, source_energy]
    exact (congrArg₂ (dirichlet B (analytic G'.group)) (hE u) (hE v)).trans (hD (S u) (S v))

#print axioms exists_h1_equiv

end Bolza.SpectralTrace.WitnessH1Transport
