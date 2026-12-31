/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.NumberedFourth
import Bolza.PaperSkeleton.SurfaceEigenregularity

/-!
# The Laplace spectrum of a surface in the quotient model

`Model.lambda1` is defined by the weak form of the Laplacian. This file states
its classical meaning for each `X : Model.Surface`.

* `laplacian X g` is `Δ g = -div grad g` for the metric of `X`.
* `exists_smooth_eigenbasis`: `L²` has a Hilbert basis of smooth functions
  with `Δ gₙ = λₙ gₙ` at every point. The values `λₙ = eigenvalue X n` satisfy
  `0 = λ₀ < λ₁ ≤ λ₂ ≤ …`, tend to infinity, and repeat by multiplicity.
* `lambda1_isLeast`: `lambda1 X` is the least positive `t` for which
  `Δ g = t g` has a nonzero smooth solution.

`eigenvalue_one` identifies `eigenvalue X 1` with `lambda1 X`.
-/

noncomputable section

namespace Bolza.PaperSkeleton.Model

open MeasureTheory
open scoped ContDiff Manifold

variable (X : Surface)

local notation "P" => 𝓘(ℝ, ThinPartFermi.Plane)
local notation "IR" => 𝓘(ℝ, ℝ)
local notation "A" => ThinPartAmbientL2.canonicalCover X.group X.disjoint
local notation "μ" => ThinPartSourceVolume.metricVolume X.group X.disjoint X.quotient

/-- The Laplacian `Δ g = -div grad g` of the surface metric. -/
def laplacian (g : X.carrier → ℝ) (y : X.carrier) : ℝ := by
  letI := regularMetric X
  exact ThinPartSourceSmooth.laplacian X.group X.disjoint X.quotient g y

/-- `L²` has a Hilbert basis with smooth representatives that satisfy the
eigenvalue equation at every point, for the spectrum counted with multiplicity. -/
theorem exists_smooth_eigenbasis :
    NumbersSpectrum X (eigenvalue X) ∧
      ∃ (b : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)) (g : ℕ → X.carrier → ℝ),
        ∀ n, ContMDiff P IR ∞ (g n) ∧ g n =ᵐ[Model.volume X] b n ∧
          ∀ y, laplacian X (g n) y = eigenvalue X n * g n y := by
  unfold laplacian
  exact exists_numbered_classical_basis X

/-- `lambda1 X` is the least positive `t` for which `Δ g = t g` has a nonzero
smooth solution. -/
theorem lambda1_isLeast :
    IsLeast {t : ℝ | 0 < t ∧ ∃ g : X.carrier → ℝ, ContMDiff P IR ∞ g ∧ g ≠ 0 ∧
      ∀ y, laplacian X g y = t * g y} (lambda1 X) := by
  letI := X.quotient.symm.compactSpace
  letI := ThinPartUniformizingAction.finite_volume X.group X.disjoint
    (ThinPartIsometryAnalytic.groups_analytic X.group)
  letI := regularMetric X
  have hm := ThinPartMetricFirstValue.mem_positiveEigenvalues_iff X.group X.disjoint
    X.quotient X.projection X.projection_eq X.localDiffeo X.pullback A
  have hl := ThinPartMetricFirstValue.firstValue_isLeast X.group X.disjoint
    X.quotient X.projection X.projection_eq X.localDiffeo X.pullback A
  have hv : Model.volume X = μ :=
    ThinPartSourceAtlasVolume.atlasVolume_eq X.group X.disjoint X.projection X.quotient
      X.projection_eq X.localDiffeo X.pullback
  rw [lambda1, ThinPartIntrinsicSpectrum.lambda1_eq_firstValue X.group X.disjoint
    X.projection X.quotient X.projection_eq X.localDiffeo X.pullback A]
  unfold laplacian
  constructor
  · obtain ⟨hpos, x, hx, he⟩ := (hm _).mp hl.1
    obtain ⟨g, hs, hgx, hΔ⟩ := (mem_eigenspace_iff_classical X _ x).mp he
    refine ⟨hpos, g, hs, ?_, hΔ⟩
    intro h0
    apply hx
    rw [hv, h0] at hgx
    exact Lp.eq_zero_iff_ae_eq_zero.mpr hgx.symm
  · rintro t ⟨ht, g, hs, hne, hΔ⟩
    apply hl.2
    apply (hm t).mpr
    refine ⟨ht, ThinPartSourceSmooth.value X.group X.disjoint X.projection X.quotient
      X.projection_eq X.localDiffeo X.pullback g hs, ?_,
      ThinPartSourceSmooth.value_mem_eigenspace X.group X.disjoint X.projection X.quotient
        X.projection_eq X.localDiffeo X.pullback A g hs t hΔ⟩
    intro h0
    apply hne
    haveI : Measure.IsOpenPosMeasure μ :=
      ⟨fun U ho hu => (ThinPartSourceVolume.metricVolume_open_positive X.group X.disjoint
        X.projection X.quotient X.projection_eq X.localDiffeo X.pullback U ho hu).ne'⟩
    have hz : g =ᵐ[μ] 0 := by
      filter_upwards [ThinPartSourceSmooth.value_ae X.group X.disjoint X.projection X.quotient
        X.projection_eq X.localDiffeo X.pullback g hs, Lp.eq_zero_iff_ae_eq_zero.mp h0] with y hy hy0
      exact hy.symm.trans hy0
    exact Measure.eq_of_ae_eq hz hs.continuous continuous_zero

end Bolza.PaperSkeleton.Model

#print axioms Bolza.PaperSkeleton.Model.exists_smooth_eigenbasis
#print axioms Bolza.PaperSkeleton.Model.lambda1_isLeast
