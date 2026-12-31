/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.Model
import Bolza.SpectralTrace.SurfaceDeck
import Bolza.ThinPartSourceVolume

noncomputable section

namespace Bolza.PaperSkeleton.Model
open MeasureTheory
open scoped UpperHalfPlane Manifold ContDiff
open Filter Topology ThinPartFermi

/-- Test an almost-everywhere statement for the native metric volume upstairs. -/
theorem ae_of_projection (X : Surface) {p : X.carrier → Prop}
    (hm : MeasurableSet {x | p x})
    (hp : ∀ᵐ z ∂(MeasureTheory.volume : Measure ℍ), p (X.projection z)) :
    ∀ᵐ x ∂ThinPartSourceVolume.metricVolume X.group X.disjoint X.quotient, p x := by
  have ht := ThinPartSourceVolume.measurePreserving X.group X.disjoint X.projection
    X.quotient X.projection_eq X.localDiffeo X.pullback
  rw [← ht.map_eq]
  apply (ae_map_iff ht.measurable.aemeasurable hm).mpr
  apply SpectralTrace.SurfaceDeck.ae_of_projection X.group X.disjoint
    (ThinPartIsometryAnalytic.groups_analytic X.group) (P := fun q => p (X.quotient q))
    (hm.preimage ht.measurable)
  simpa only [X.projection_eq] using hp

/-- A continuous lift determines a continuous representative for the same surface volume. -/
theorem continuous_representative (X : Surface) {u : X.carrier → ℝ} (hu : Measurable u)
    {f : ℍ → ℝ} (hf : Continuous f)
    (ha : f =ᵐ[(MeasureTheory.volume : Measure ℍ)] (fun z => u (X.projection z))) :
    ∃ g : X.carrier → ℝ, Continuous g ∧ g =ᵐ[volume X] u ∧ ∀ z, g (X.projection z) = f z := by
  have hi := SpectralTrace.SurfaceDeck.invariant_of_ae_lift X.group X.disjoint
    (ThinPartIsometryAnalytic.groups_analytic X.group) X.projection
    (fun γ z => by
      rw [← X.projection_eq, ← X.projection_eq,
        ThinPartAmbientCharts.projection_invariant X.group γ z]) hf ha
  obtain ⟨g, hg, he⟩ := SpectralTrace.SurfaceDeck.continuous_descent X.group X.quotient f hf hi
  have hp : ∀ z, g (X.projection z) = f z := by
    simpa only [X.projection_eq] using he
  refine ⟨g, hg, ?_, hp⟩
  rw [volume, ThinPartSourceAtlasVolume.atlasVolume_eq X.group X.disjoint X.projection
    X.quotient X.projection_eq X.localDiffeo X.pullback]
  apply ae_of_projection X (p := fun x => g x = u x) (measurableSet_eq_fun hg.measurable hu)
  filter_upwards [ha] with z hz
  exact (hp z).trans hz

/-- A continuous function on the surface is determined by its lift almost everywhere. -/
theorem eq_of_projection_ae (X : Surface) {g h : X.carrier → ℝ}
    (hg : Continuous g) (hh : Continuous h)
    (he : g ∘ X.projection =ᵐ[(MeasureTheory.volume : Measure ℍ)] h ∘ X.projection) :
    g = h := by
  have hc := X.localDiffeo.contMDiff.continuous
  have hu := SpectralTrace.SurfaceDeck.lift_unique (hg.comp hc) (hh.comp hc) he
  funext x
  obtain ⟨z, rfl⟩ := projection_surjective X x
  exact congrFun hu z

/-- Smoothness is local on the analytic covering, including at chart overlaps. -/
theorem smooth_of_projection (X : Surface) {g : X.carrier → ℝ}
    (hf : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ (g ∘ X.projection)) :
    ContMDiff 𝓘(ℝ, Plane) 𝓘(ℝ, ℝ) ∞ g := by
  intro x
  obtain ⟨z, rfl⟩ := projection_surjective X x
  let s := (X.localDiffeo z).localInverse
  have hs : ContMDiffAt 𝓘(ℝ, Plane) 𝓘(ℝ, ℂ) ∞ s (X.projection z) :=
    (X.localDiffeo z).contMDiffAt_localInverse.of_le (by simp)
  have he : (g ∘ X.projection) ∘ s =ᶠ[𝓝 (X.projection z)] g := by
    filter_upwards [(X.localDiffeo z).localInverse_eventuallyEq_right] with y hy
    exact congrArg g hy
  exact ((hf _).comp (X.projection z) hs).congr_of_eventuallyEq he.symm

/-- Descend a smooth lift that represents the measurable function almost everywhere. -/
theorem smooth_representative (X : Surface) {u : X.carrier → ℝ} (hu : Measurable u)
    {f : ℍ → ℝ} (hf : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ f)
    (ha : f =ᵐ[(MeasureTheory.volume : Measure ℍ)] (fun z => u (X.projection z))) :
    ∃ g : X.carrier → ℝ, ContMDiff 𝓘(ℝ, Plane) 𝓘(ℝ, ℝ) ∞ g ∧
      g =ᵐ[volume X] u ∧ g ∘ X.projection = f := by
  obtain ⟨g, _, he, hp⟩ := continuous_representative X hu hf.continuous ha
  have hl : g ∘ X.projection = f := funext hp
  exact ⟨g, smooth_of_projection X (hl.symm ▸ hf), he, hl⟩

end Bolza.PaperSkeleton.Model

#print axioms Bolza.PaperSkeleton.Model.ae_of_projection
#print axioms Bolza.PaperSkeleton.Model.continuous_representative
#print axioms Bolza.PaperSkeleton.Model.eq_of_projection_ae
#print axioms Bolza.PaperSkeleton.Model.smooth_of_projection
#print axioms Bolza.PaperSkeleton.Model.smooth_representative
