/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.BolzaSpectralInputDefs
import Bolza.SpectralTrace.EigenGradient
import Bolza.T3NativeWPMeasure
import Bolza.WPNativeCoverMeasureTransport

/-! Descend the DL19 smooth eigenfunction lift to the original Bolza curve.
The construction gives a continuous representative of each first eigenfunction. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.KYBall.FirstEigenRepresentative

open Filter GluedCurve MeasureTheory Set Topology
open scoped ContDiff UpperHalfPlane
open ThinPartAmbientCharts (localChart localChart_source)
open ThinPartEmbeddedCollar (Ambient ambientOrbit)
open WPNativeBolzaEvaluation (Geometry)
open BolzaSpectralInput (eigenspace lambdaB nativeVolume)

variable (G : Geometry) (A : ThinPartAmbientL2.Cover G.group G.disjoint)

section

open scoped Manifold

attribute [local instance] T3AxialBaseline.sourcePseudoMetric
  T3AxialBaseline.sourceCharts T3AxialBaseline.sourceManifold

set_option backward.isDefEq.respectTransparency false in
theorem lambda_nonneg : 0 ≤ lambdaB G A := by
  letI : CompactSpace Space := CurveAtlas.topology_model.1
  letI := LocalMaximalityModelMetric.bundle (gC := G.metric)
  apply le_of_lt
  exact ThinPartSourceThin.firstValue_pos G.group G.disjoint G.projection G.quotient
    G.projection_eq G.localDiffeo (LocalMaximalityCurveDensityRegularity.cover_isometry
      G.metric G.projection G.localDiffeo G.pullback) A

end

theorem eq_of_ae_eq {u v : Space → ℝ} (hu : Continuous u) (hv : Continuous v)
    (h : u =ᵐ[nativeVolume G] v) : u = v := by
  letI nativeVolumePositive : (nativeVolume G).IsOpenPosMeasure := by
    rw [BolzaSpectralInput.nativeVolume, WPNativeBolzaEvaluation.native_area G]
    exact T3NativeWPMeasure.positive_native_volume G
  exact (Continuous.ae_eq_iff_eq (nativeVolume G) hu hv).mp h

private theorem continuous_of_lift_smooth {f : ℍ → ℝ}
    (hf : ContDiffOn ℝ ∞ (f ∘ UpperHalfPlane.ofComplex) UpperHalfPlane.upperHalfPlaneSet) :
    Continuous f := by
  have h := hf.continuousOn.comp_continuous UpperHalfPlane.continuous_coe
    (fun w => w.im_pos)
  have he : (f ∘ UpperHalfPlane.ofComplex) ∘ UpperHalfPlane.coe = f := by
    funext z
    change f (UpperHalfPlane.ofComplex (z : ℂ)) = f z
    rw [UpperHalfPlane.ofComplex_apply]
  exact he ▸ h

private theorem descend {f : ℍ → ℝ} (hf : Continuous f)
    (hDeck : ∀ (g : G.group) (z : ℍ), f ((g : ℍ ≃ᵢ ℍ) z) = f z) :
    ∃ u : Space → ℝ, Continuous u ∧ ∀ z, u (G.projection z) = f z := by
  let d : Ambient G.group → ℝ := Quotient.lift f (by
    intro z w h
    change ∃ g : G.group, (g : ℍ ≃ᵢ ℍ) z = w at h
    obtain ⟨g, rfl⟩ := h
    exact (hDeck g z).symm)
  have hd : Continuous d := by
    apply (isQuotientMap_quotient_mk' (s := ambientOrbit G.group)).continuous_iff.mpr
    exact hf
  refine ⟨d ∘ G.quotient.symm, hd.comp G.quotient.symm.continuous, fun z => ?_⟩
  rw [Function.comp_apply, ← G.projection_eq, G.quotient.symm_apply_apply] <;> rfl

private theorem ae_of_lift (A : ThinPartAmbientL2.Cover G.group G.disjoint)
    {P : Space → Prop} (hm : MeasurableSet {p | P p})
    (hp : ∀ᵐ z ∂(volume : Measure ℍ), P (G.projection z)) :
    ∀ᵐ p ∂nativeVolume G, P p := by
  let U := fun n => WPNativeCoverMeasureTransport.sourcePatch G.group G.disjoint
    G.quotient (A.point n).out
  have hU (n : ℕ) : U n =
      G.quotient.symm ⁻¹' (localChart G.group G.disjoint (A.point n).out).source := by
    change WPNativeCoverMeasureTransport.sourcePatch G.group G.disjoint
      G.quotient (A.point n).out = _
    rw [WPNativeCoverMeasureTransport.sourcePatch, localChart_source]
  have hcov : (nativeVolume G).restrict (⋃ n, U n) = nativeVolume G := by
    simp only [hU, ← preimage_iUnion, A.covers, preimage_univ, Measure.restrict_univ]
  rw [← hcov, ae_restrict_iUnion_eq, eventually_iSup]
  intro n
  let V := WPNativeCoverMeasureTransport.upperPatch G.group G.disjoint (A.point n).out
  have hmp : MeasurePreserving G.projection ((volume : Measure ℍ).restrict V)
      ((nativeVolume G).restrict (U n)) :=
    WPNativeCoverMeasureTransport.restricted_measure_preserving G.group G.disjoint
      G.projection G.quotient G.projection_eq G.metric G.localDiffeo G.pullback (A.point n).out
  have hmap : Measure.map G.projection ((volume : Measure ℍ).restrict V) =
      (nativeVolume G).restrict (U n) := hmp.map_eq
  change ∀ᵐ p ∂(nativeVolume G).restrict (U n), P p
  rw [← hmap, ae_map_iff hmp.aemeasurable hm]
  exact ae_restrict_of_ae hp

private theorem representative_ae (A : ThinPartAmbientL2.Cover G.group G.disjoint)
    {v : Lp ℝ 2 (nativeVolume G)} {u : Space → ℝ}
    (hu : Continuous u) (h : ∀ᵐ z ∂(volume : Measure ℍ), u (G.projection z) = v (G.projection z)) :
    u =ᵐ[nativeVolume G] (v : Space → ℝ) := by
  have hv := (Lp.aestronglyMeasurable v).aemeasurable
  have hp := WPNativeCoverMeasureTransport.quasi_measure_preserving G.group G.disjoint
    G.projection G.quotient G.projection_eq G.metric G.localDiffeo G.pullback
  have hvm : Measurable (hv.mk (v : Space → ℝ)) := hv.measurable_mk
  have hLift : ∀ᵐ z ∂(volume : Measure ℍ), u (G.projection z) = hv.mk v (G.projection z) := by
    filter_upwards [h, hp.ae hv.ae_eq_mk] with z hz hvmz
    exact hz.trans hvmz
  have hNative : u =ᵐ[nativeVolume G] hv.mk v :=
    ae_of_lift G A (measurableSet_eq_fun hu.measurable hvm) hLift
  exact hNative.trans hv.ae_eq_mk.symm

/-- The representative at a native spectral level has the exact native L²
class, a smooth lift and the classical equation on the same cover. -/
theorem exists_representative_at {e : ℝ} {v : Lp ℝ 2 (nativeVolume G)}
    (hv : v ∈ SpectralTrace.EigenRegularityNative.eigenspaceAt G A e) :
    ∃ u : Space → ℝ, Continuous u ∧ u =ᵐ[nativeVolume G] (v : Space → ℝ) ∧
      ContDiffOn ℝ ∞ ((u ∘ G.projection) ∘ UpperHalfPlane.ofComplex)
        UpperHalfPlane.upperHalfPlaneSet ∧
      ∀ z : ℍ, TauCeti.UpperHalfPlane.hyperbolicLaplacian
        (fun w => (u (G.projection w) : ℂ)) z =
          (e : ℂ) * (u (G.projection z) : ℂ) := by
  letI := ThinPartAmbientCharts.action G.group
  obtain ⟨f, hf, hfae, hDeck, hΔ⟩ := SpectralTrace.EigenGradient.exists_smooth_lift G A hv
  obtain ⟨u, hu, hLift⟩ := descend G (continuous_of_lift_smooth hf) hDeck
  have hLiftAE : (fun z : ℍ => u (G.projection z)) =ᵐ[volume] f := ae_of_all _ hLift
  have hNative := representative_ae G A hu (hLiftAE.trans hfae)
  have hLiftEq : u ∘ G.projection = f := funext hLift
  have hLiftComplex : (fun w : ℍ => (u (G.projection w) : ℂ)) = fun w => (f w : ℂ) :=
    funext fun w => congrArg (fun x : ℝ => (x : ℂ)) (hLift w)
  refine ⟨u, hu, hNative, ?_, ?_⟩
  · rw [hLiftEq]
    exact hf
  · intro z
    rw [hLiftComplex, hLift]
    exact hΔ z

/-- A continuous native representative of the first eigenspace. -/
theorem exists_representative {v : Lp ℝ 2 (nativeVolume G)} (hv : v ∈ eigenspace G A) :
    ∃ u : Space → ℝ, Continuous u ∧ u =ᵐ[nativeVolume G] (v : Space → ℝ) ∧
      ContDiffOn ℝ ∞ ((u ∘ G.projection) ∘ UpperHalfPlane.ofComplex)
        UpperHalfPlane.upperHalfPlaneSet ∧
      ∀ z : ℍ, TauCeti.UpperHalfPlane.hyperbolicLaplacian
        (fun w => (u (G.projection w) : ℂ)) z =
          (lambdaB G A : ℂ) * (u (G.projection z) : ℂ) :=
  exists_representative_at G A (e := lambdaB G A) hv

end Bolza.KYBall.FirstEigenRepresentative

#print axioms Bolza.KYBall.FirstEigenRepresentative.exists_representative_at
#print axioms Bolza.KYBall.FirstEigenRepresentative.exists_representative
