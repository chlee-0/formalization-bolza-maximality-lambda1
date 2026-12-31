/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.Model
import Bolza.ThinPartSourceSmooth

namespace Bolza.PaperSkeleton.Model
open MeasureTheory
open scoped Manifold ContDiff

/-- A smooth representative of a weak eigenvector satisfies the native equation a.e. -/
theorem laplacian_ae_of_smooth_eigenvector (X : Surface) (t : ℝ)
    (x : Lp ℝ 2 (ThinPartSourceVolume.metricVolume X.group X.disjoint X.quotient))
    (g : X.carrier → ℝ) (hs : ContMDiff 𝓘(ℝ, ThinPartFermi.Plane) 𝓘(ℝ, ℝ) ∞ g)
    (he : g =ᵐ[volume X] x) :
    letI := regularMetric X
    let A := ThinPartAmbientL2.canonicalCover X.group X.disjoint
    x ∈ ThinPartSourceOperator.eigenspace X.group X.disjoint X.projection X.quotient
      X.projection_eq X.localDiffeo X.pullback A t →
    ∀ᵐ y ∂volume X, ThinPartSourceSmooth.laplacian X.group X.disjoint X.quotient g y = t * g y := by
  letI := regularMetric X
  dsimp only
  let A := ThinPartAmbientL2.canonicalCover X.group X.disjoint
  intro hx
  rw [volume, ThinPartSourceAtlasVolume.atlasVolume_eq X.group X.disjoint X.projection
    X.quotient X.projection_eq X.localDiffeo X.pullback] at he ⊢
  let b := ThinPartSourceSmooth.element X.group X.disjoint X.projection X.quotient
    X.projection_eq X.localDiffeo X.pullback A g hs
  have hb : b.val = x := by
    unfold b
    rw [ThinPartSourceSmooth.element_value]
    apply Lp.ext
    filter_upwards [ThinPartSourceSmooth.value_ae X.group X.disjoint X.projection X.quotient
      X.projection_eq X.localDiffeo X.pullback g hs, he] with y hgy hey
    exact hgy.trans hey
  rw [← hb] at hx
  obtain ⟨hd, hdv⟩ := (ThinPartSourceOperator.eigenspace_iff X.group X.disjoint X.projection
    X.quotient X.projection_eq X.localDiffeo X.pullback A t b.val).mp hx
  have hl := ThinPartSourceSmooth.laplace_ae X.group X.disjoint X.projection X.quotient
    X.projection_eq X.localDiffeo X.pullback A g hs
  change ∀ᵐ y ∂ThinPartSourceVolume.metricVolume X.group X.disjoint X.quotient,
    ThinPartSourceOperator.laplace X.group X.disjoint X.projection X.quotient
      X.projection_eq X.localDiffeo X.pullback A ⟨b.val, hd⟩ y = _ at hl
  rw [hdv, hb] at hl
  filter_upwards [hl, Lp.coeFn_smul t x, he] with y hy hm hyx
  rw [← hy, hm, Pi.smul_apply, smul_eq_mul, hyx]

/-- Continuity and full support upgrade the native equation to every point. -/
theorem laplacian_of_smooth_eigenvector (X : Surface) (t : ℝ)
    (x : Lp ℝ 2 (ThinPartSourceVolume.metricVolume X.group X.disjoint X.quotient))
    (g : X.carrier → ℝ) (hs : ContMDiff 𝓘(ℝ, ThinPartFermi.Plane) 𝓘(ℝ, ℝ) ∞ g)
    (he : g =ᵐ[volume X] x) :
    letI := regularMetric X
    let A := ThinPartAmbientL2.canonicalCover X.group X.disjoint
    x ∈ ThinPartSourceOperator.eigenspace X.group X.disjoint X.projection X.quotient
      X.projection_eq X.localDiffeo X.pullback A t →
    ∀ y, ThinPartSourceSmooth.laplacian X.group X.disjoint X.quotient g y = t * g y := by
  letI := regularMetric X
  dsimp only
  intro hx
  have ha := laplacian_ae_of_smooth_eigenvector X t x g hs he hx
  letI : Measure.IsOpenPosMeasure (volume X) := by
    rw [volume, ThinPartSourceAtlasVolume.atlasVolume_eq X.group X.disjoint X.projection
      X.quotient X.projection_eq X.localDiffeo X.pullback]
    constructor
    intro U ho hu
    exact (ThinPartSourceVolume.metricVolume_open_positive X.group X.disjoint X.projection
      X.quotient X.projection_eq X.localDiffeo X.pullback U ho hu).ne'
  have hc : Continuous (ThinPartSourceSmooth.laplacian X.group X.disjoint X.quotient g) := by
    have hd := ThinPartSourceTests.divergence_continuous X.group X.disjoint X.projection
      X.quotient X.projection_eq X.localDiffeo
      (ThinPartSourceSmooth.gradient X.group X.disjoint X.quotient g)
      (ThinPartSourceSmooth.gradientTest X.group X.disjoint X.projection X.quotient
        X.projection_eq X.localDiffeo g hs).regular
    rw [ThinPartMetricDivergence.source_divergence X.group X.disjoint X.projection
      X.quotient X.projection_eq X.localDiffeo X.pullback
      (ThinPartSourceSmooth.gradient X.group X.disjoint X.quotient g)
      (ThinPartSourceSmooth.gradientTest X.group X.disjoint X.projection X.quotient
        X.projection_eq X.localDiffeo g hs).regular] at hd
    exact hd.neg
  have hmul : Continuous (fun y => t * g y) := continuous_const.mul hs.continuous
  exact congrFun ((hc.ae_eq_iff_eq (volume X) hmul).mp ha)

end Bolza.PaperSkeleton.Model

#print axioms Bolza.PaperSkeleton.Model.laplacian_ae_of_smooth_eigenvector
#print axioms Bolza.PaperSkeleton.Model.laplacian_of_smooth_eigenvector
