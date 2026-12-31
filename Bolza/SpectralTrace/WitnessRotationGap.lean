/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.MarkedFirstData
import Bolza.SpectralTrace.FirstMultiplicityJoin
import Bolza.SpectralTrace.NativeSixthSlot
import Bolza.SpectralTrace.WitnessH1Transport
import Bolza.SpectralTrace.WitnessRotationSector
import Bolza.ThinPartSourceEquivariance
import Bolza.T3NativeBaselineActual
import Bolza.TheoryTop.Marked.Gap

/-! The checked marked rotation gap transfers to the same full native
Rayleigh problem for any Bolza witness. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Bolza.SpectralTrace.WitnessRotationGap

open GluedCurve MeasureTheory
open scoped ContDiff Manifold UpperHalfPlane InnerProductSpace
open WPNativeBolzaEvaluation (Geometry)
open BolzaSpectralInput (nativeVolume eigenspace lambdaB)
open KYBall
open ThinPartSourceEquivariance (measureL2 measureL2_ae)

attribute [local instance] T3AxialBaseline.sourcePseudoMetric
  T3AxialBaseline.sourceCharts T3AxialBaseline.sourceManifold

private abbrev coverMetric (G : Geometry) := LocalMaximalityCurveDensityRegularity.cover_isometry
  G.metric G.projection G.localDiffeo G.pullback

private theorem eigenspace_of_weak (G : Geometry)
    (A : ThinPartAmbientL2.Cover G.group G.disjoint)
    (u : Reference.H1 G A) (e : ℝ)
    (h : ∀ v, Reference.energy G A u v = e * Reference.mass G A u v) :
    Reference.value G A u ∈ EigenRegularityNative.eigenspaceAt G A e := by
  letI := LocalMaximalityModelMetric.bundle (gC := G.metric)
  let x := Reference.value G A u
  apply (ThinPartSourceOperator.eigenspace_iff G.group G.disjoint G.projection G.quotient
    G.projection_eq G.localDiffeo (coverMetric G) A e x).mpr
  apply (ThinPartSourceOperator.operator_graph_iff G.group G.disjoint G.projection G.quotient
    G.projection_eq G.localDiffeo (coverMetric G) A x (e • x)).mpr
  refine ⟨u, rfl, fun v => ?_⟩
  rw [← KYBall.HLineMinMax.energy_eq_dirichlet G A, real_inner_smul_left]
  exact h v

private theorem transfer (G G' : Geometry)
    (A : ThinPartAmbientL2.Cover G.group G.disjoint)
    (B : ThinPartAmbientL2.Cover G'.group G'.disjoint)
    (hgap : TheoryTop.Marked.Gap.NativeGap G' B) :
    TheoryTop.Marked.Gap.NativeGap G A := by
  obtain ⟨E, hvalue, hD⟩ := WitnessH1Transport.exists_h1_equiv G G' A B
  let hm := WitnessSpectralTransport.native_volume_eq G G'
  let U := measureL2 hm
  have hvalues (u : Reference.H1 G A) : Reference.value G' B (E u) = U (Reference.value G A u) := by
    let v : Lp ℝ 2 (nativeVolume G) := Reference.value G A u
    let w : Lp ℝ 2 (nativeVolume G') := Reference.value G' B (E u)
    change w = U v
    have hTransport : ∀ᵐ x ∂nativeVolume G', w x = v x := hvalue u
    have hRebase : ∀ᵐ x ∂nativeVolume G', U v x = v x := by
      letI := LocalMaximalityModelMetric.bundle (gC := G.metric)
      exact measureL2_ae (ν := nativeVolume G) (ξ := nativeVolume G') hm v
    apply Lp.ext
    filter_upwards [hTransport, hRebase] with x hTransportₓ hRebaseₓ
    exact hTransportₓ.trans hRebaseₓ.symm
  have hmass (u v : Reference.H1 G A) : Reference.mass G' B (E u) (E v) = Reference.mass G A u v := by
    change ⟪Reference.value G' B (E u), Reference.value G' B (E v)⟫_ℝ =
      ⟪Reference.value G A u, Reference.value G A v⟫_ℝ
    rw [hvalues u, hvalues v, U.inner_map_map]
  have hfirst := (WitnessSpectralTransport.spectral_eq G G' A B).1
  have hE (u : Reference.H1 G A) (hu : Reference.value G A u ∈ eigenspace G A) :
      Reference.value G' B (E u) ∈ eigenspace G' B := by
    letI := LocalMaximalityModelMetric.bundle (gC := G.metric)
    obtain ⟨w, hw, hweak⟩ := EigenRegularityNative.eigenspace_weak G A hu
    have he : w = u := Subtype.ext hw
    subst w
    apply eigenspace_of_weak G' B (E u) (lambdaB G' B)
    intro v
    obtain ⟨v, rfl⟩ := E.surjective v
    rw [hD, hmass, ← hfirst, KYBall.HLineMinMax.energy_eq_dirichlet G A]
    exact hweak v
  intro F hF hON r hr _ hortho
  let F' := fun i => E (F i)
  have hr' : E r ∈ NativeRotationSector.rhoSector G' B :=
    WitnessRotationSector.sector G G' A B E.toLinearMap hvalue (Submodule.mem_map_of_mem hr)
  have hb := hgap F' (fun i => hE (F i) (hF i))
    (fun i j => (hmass (F i) (F j)).trans (hON i j)) (E r) hr'
    (NativeRotationSector.sector_mean_zero G' B (E r) hr')
    (fun i => (hmass (F i) r).trans (hortho i))
  change 10 * Reference.mass G' B (E r) (E r) ≤ Reference.energy G' B (E r) (E r) at hb
  rwa [hmass, hD] at hb

/-- Rotation-sector gap at ten for every Bolza witness and Borel cover. -/
theorem native_gap (G : Geometry) (A : ThinPartAmbientL2.Cover G.group G.disjoint) :
    TheoryTop.Marked.Gap.NativeGap G A := by
  let M := KYBall.MarkedFrameTypes.markedGeometry
  let B := ThinPartAmbientL2.canonicalCover M.group M.disjoint
  exact transfer G M A B (KYBall.MarkedFirstData.native_gap B (NativeSixthSlot.sixth_slot_gt M B))

set_option maxHeartbeats 1000000 in
/-- The native Dirichlet inequality on the rotation sector orthogonal to the
entire first eigenspace. -/
theorem sector_gap (G : Geometry) (A : ThinPartAmbientL2.Cover G.group G.disjoint) :
    TheoryTop.Marked.Gap.SectorGap G A := by
  letI := LocalMaximalityModelMetric.bundle (gC := G.metric)
  intro r hrS _ hOrth
  obtain ⟨E, hE, _, hON⟩ := T3NativeBaselineActual.orthonormal_eigenframe_of_finrank G A
    (FirstMultiplicityJoin.first_multiplicity G A)
  have h := native_gap G A E hE hON r hrS
    (NativeRotationSector.sector_mean_zero G A r hrS)
    (fun i => (Submodule.mem_orthogonal _ _).mp hOrth _ (hE i))
  change 10 * ⟪Reference.value G A r, Reference.value G A r⟫_ℝ ≤ Reference.energy G A r r at h
  rwa [real_inner_self_eq_norm_sq, KYBall.HLineMinMax.energy_eq_dirichlet] at h

#print axioms native_gap
#print axioms sector_gap

end Bolza.SpectralTrace.WitnessRotationGap
