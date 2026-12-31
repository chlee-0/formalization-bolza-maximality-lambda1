/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.SpectralTrace.NativeDeckVolume
import Bolza.ThinPartAmbientVolume


noncomputable section

namespace Bolza.SpectralTrace.SurfaceDeck

open Filter MeasureTheory Set
open scoped UpperHalfPlane
open ThinPartAmbientCharts (action)
private theorem upper_open_positive :
    Measure.IsOpenPosMeasure (volume : Measure ℍ) := by
  constructor
  intro U hU hne
  let L := ThinPartFermi.homeomorph 1 one_ne_zero
  have hp := ThinPartFermiVolume.lift_measurePreserving 1 zero_lt_one
  obtain ⟨z, hz⟩ := hne
  have hn : (L ⁻¹' U).Nonempty := ⟨L.symm z, by simpa only [mem_preimage, L.apply_symm_apply] using hz⟩
  have hpos := ThinPartAmbientVolume.coordinate_open_positive (L ⁻¹' U)
    (hU.preimage L.continuous) hn
  rw [ThinPartAmbientVolume.coordinateVolume_eq] at hpos
  have hpre : ThinPartFermiVolume.area 1 (L ⁻¹' U) = (volume : Measure ℍ) U :=
    hp.measure_preimage hU.measurableSet.nullMeasurableSet
  rw [← hpre]
  exact hpos.ne'

/-- A continuous representative of a pulled-back source function is deck invariant everywhere. -/
theorem invariant_of_ae_lift {M : Type*} (Γ : Subgroup (ℍ ≃ᵢ ℍ))
    (hd : ThinPartAmbientCharts.LocalDisjoint Γ) (ha : ThinPartAmbientCharts.AnalyticAction Γ)
    (pr : ℍ → M) (hi : ∀ (γ : Γ) (z : ℍ), pr ((γ : ℍ ≃ᵢ ℍ) z) = pr z)
    {u : M → ℝ} {f : ℍ → ℝ}
    (hf : Continuous f) (hae : f =ᵐ[(volume : Measure ℍ)] (fun z => u (pr z))) :
    letI := action Γ
    ∀ (γ : Γ) (z : ℍ), f (γ • z) = f z := by
  letI := action Γ
  letI := upper_open_positive
  intro γ z
  have hp := NativeDeckVolume.measurePreserving Γ hd ha γ
  have h : (fun w : ℍ => f (γ • w)) =ᵐ[volume] f := by
    filter_upwards [hp.quasiMeasurePreserving.ae hae, hae] with w hw hfw
    change f (γ • w) = u (pr (γ • w)) at hw
    exact hw.trans ((congrArg u (hi γ w)).trans hfw.symm)
  exact congrFun (((hf.comp (γ : ℍ ≃ᵢ ℍ).continuous).ae_eq_iff_eq volume hf).mp h) z

/-- A continuous invariant lift descends along any homeomorphic quotient model. -/
theorem continuous_descent {M : Type*} [TopologicalSpace M] (Γ : Subgroup (ℍ ≃ᵢ ℍ))
    (e : ThinPartEmbeddedCollar.Ambient Γ ≃ₜ M) (f : ℍ → ℝ) (hf : Continuous f)
    (hi : ∀ (γ : Γ) (z : ℍ), f ((γ : ℍ ≃ᵢ ℍ) z) = f z) :
    ∃ g : M → ℝ, Continuous g ∧ ∀ z, g (e (ThinPartEmbeddedCollar.ambientProjection Γ z)) = f z := by
  let v : ThinPartEmbeddedCollar.Ambient Γ → ℝ := Quotient.lift f (by
    intro z w h
    obtain ⟨γ, rfl⟩ := (ThinPartEmbeddedCollar.ambientProjection_eq_iff Γ z w).mp
      (Quotient.sound h)
    exact (hi γ z).symm)
  have hv : Continuous v := by
    apply (isQuotientMap_quotient_mk' (s := ThinPartEmbeddedCollar.ambientOrbit Γ)).continuous_iff.mpr
    exact hf
  refine ⟨v ∘ e.symm, hv.comp e.symm.continuous, fun z => ?_⟩
  rw [Function.comp_apply, e.symm_apply_apply]
  rfl

open ThinPartEmbeddedCollar ThinPartAmbientCharts ThinPartAmbientVolume

/-- Null exceptions upstairs descend through the countable branch cover. -/
theorem ae_of_projection (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    (ha : AnalyticAction Γ) {P : Ambient Γ → Prop} (hm : MeasurableSet {x | P x})
    (hp : ∀ᵐ z ∂(volume : Measure ℍ), P (ambientProjection Γ z)) :
    ∀ᵐ x ∂metricVolume Γ h, P x := by
  obtain ⟨S, hS, hc⟩ := exists_countable_charts Γ h
  have hall : ∀ᵐ x ∂(metricVolume Γ h).restrict (⋃ z ∈ S, (localChart Γ h z).source), P x := by
    rw [ae_restrict_biUnion_iff (fun z => (localChart Γ h z).source) hS]
    intro z _
    have ht := projection_branch_measurePreserving Γ h ha z
    rw [localChart_source, ← ht.map_eq]
    exact (ae_map_iff ht.measurable.aemeasurable hm).mpr (ae_restrict_of_ae hp)
  rwa [hc, Measure.restrict_univ] at hall

/-- Continuous representatives of the same lift agree at every point. -/
theorem lift_unique {f g : ℍ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : f =ᵐ[(volume : Measure ℍ)] g) : f = g := by
  letI := upper_open_positive
  exact (hf.ae_eq_iff_eq volume hg).mp h

end Bolza.SpectralTrace.SurfaceDeck

#print axioms Bolza.SpectralTrace.SurfaceDeck.invariant_of_ae_lift
#print axioms Bolza.SpectralTrace.SurfaceDeck.continuous_descent
#print axioms Bolza.SpectralTrace.SurfaceDeck.ae_of_projection
#print axioms Bolza.SpectralTrace.SurfaceDeck.lift_unique
