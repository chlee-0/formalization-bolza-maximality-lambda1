/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.NumberedWeakBasis
import Bolza.PaperSkeleton.SurfaceClassical
import Bolza.PaperSkeleton.SurfaceGradientTest
import Bolza.PaperSkeleton.SurfaceWeakGradient
import Bolza.SpectralTrace.EigenRegularitySobolev
import Bolza.ThinPartSourceSmoothEigen

noncomputable section

namespace Bolza.PaperSkeleton.Model

open MeasureTheory Set TopologicalSpace
open scoped ContDiff Gradient InnerProductSpace Manifold UpperHalfPlane
open SurfacePatch SurfaceGradient SurfaceGradientLp SurfaceGradientTest SurfaceH1Test SurfaceWeakGradient
open SpectralTrace.EigenRegularityCoordinates SpectralTrace.EigenRegularityInterior

variable (X : Surface)

local notation "P" => 𝓘(ℝ, ThinPartFermi.Plane)
local notation "IR" => 𝓘(ℝ, ℝ)
local notation "A" => ThinPartAmbientL2.canonicalCover X.group X.disjoint
local notation "μ" => ThinPartSourceVolume.metricVolume X.group X.disjoint X.quotient
local notation "J" => ThinPartSourceH1.value X.group X.disjoint X.projection X.quotient
  X.projection_eq X.localDiffeo X.pullback A
local notation "E" => ThinPartSourceOperator.eigenspace X.group X.disjoint X.projection X.quotient
  X.projection_eq X.localDiffeo X.pullback A

/-- The full weak equation supplies the local Sobolev equation on each cover patch. -/
theorem local_weak_data_of_eigenvector (t : ℝ) {v : Lp ℝ 2 μ}
    (hv : v ∈ E t) : LocalWeakData t (coordinateLift (v ∘ X.projection)) := by
  obtain ⟨u, hu, hw⟩ := (mem_eigenspace_iff_weak X t v).mp hv
  intro x hx
  obtain ⟨z, Ω, hxΩ, hc, hs⟩ := exists_patch X x hx
  have hΩ : (Ω : Set Plane) ⊆ sheet X z := subset_closure.trans hs
  have hv₂ : MemLp (v : X.carrier → ℝ) 2 (Model.volume X) := by
    rw [Model.volume, ThinPartSourceAtlasVolume.atlasVolume_eq X.group X.disjoint X.projection
      X.quotient X.projection_eq X.localDiffeo X.pullback]
    exact Lp.memLp v
  have hm := lift_memLp_patch X hv₂ z Ω hc ⟨x, hxΩ⟩ hs
  have hd := (planarGradient_memLp X A z u).mono_measure (Measure.restrict_mono hΩ le_rfl)
  have hD := planarGradient_weak X A z Ω hc hs u
  change TauCeti.HasWeakFDerivOn MeasureTheory.volume Ω (coordinateLift (J u ∘ X.projection))
    (fun p => innerSL ℝ (planarGradient X A z u p)) at hD
  rw [hu] at hD
  refine ⟨Ω, hxΩ, hc, hs.trans (sheet_subset_upper X z), ?_⟩
  apply SpectralTrace.EigenRegularitySobolev.w1p_and_weak_of_gradient hm hd hD
  intro φ
  rw [← h1Test_energy X A z hΩ u φ, hw (h1Test X A z hΩ φ), h1Test_mass X A v z hΩ φ,
    ← integral_const_mul]
  apply integral_congr_ae
  exact ae_of_all _ fun p => by ring

/-- The native weak eigenspace is the L² image of smooth pointwise eigenfunctions. -/
theorem mem_eigenspace_iff_classical (t : ℝ) (v : Lp ℝ 2 μ) :
    letI := regularMetric X
    v ∈ E t ↔ ∃ g : X.carrier → ℝ, ContMDiff P IR ∞ g ∧ g =ᵐ[Model.volume X] v ∧
      ∀ y, ThinPartSourceSmooth.laplacian X.group X.disjoint X.quotient g y = t * g y := by
  letI := regularMetric X
  constructor
  · intro h
    exact classical_of_local_weak_data X t v (local_weak_data_of_eigenvector X t h) h
  · rintro ⟨g, hg, he, hΔ⟩
    have hmem := ThinPartSourceSmooth.value_mem_eigenspace X.group X.disjoint X.projection
      X.quotient X.projection_eq X.localDiffeo X.pullback A g hg t hΔ
    have hm : Model.volume X = μ :=
      ThinPartSourceAtlasVolume.atlasVolume_eq X.group X.disjoint X.projection X.quotient
        X.projection_eq X.localDiffeo X.pullback
    rw [hm] at he
    have hv : ThinPartSourceSmooth.value X.group X.disjoint X.projection X.quotient
        X.projection_eq X.localDiffeo X.pullback g hg = v := by
      apply Lp.ext
      filter_upwards [ThinPartSourceSmooth.value_ae X.group X.disjoint X.projection X.quotient
        X.projection_eq X.localDiffeo X.pullback g hg, he] with y hgy hey
      exact hgy.trans hey
    exact hv ▸ hmem

/-- The real L² Hilbert basis has smooth representatives for the numbered spectrum. -/
theorem exists_numbered_classical_basis :
    letI := regularMetric X
    NumbersSpectrum X (eigenvalue X) ∧
      ∃ (b : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)) (g : ℕ → X.carrier → ℝ),
        ∀ n, ContMDiff P IR ∞ (g n) ∧ g n =ᵐ[Model.volume X] b n ∧
          ∀ y, ThinPartSourceSmooth.laplacian X.group X.disjoint X.quotient (g n) y =
            eigenvalue X n * g n y := by
  letI := regularMetric X
  obtain ⟨b, hb⟩ := exists_numbered_operator_basis X
  have h (n : ℕ) := (mem_eigenspace_iff_classical X (eigenvalue X n) (b n)).mp (hb n)
  exact ⟨eigenvalue_spec X, b, fun n => (h n).choose, fun n => (h n).choose_spec⟩

end Bolza.PaperSkeleton.Model

#print axioms Bolza.PaperSkeleton.Model.local_weak_data_of_eigenvector
#print axioms Bolza.PaperSkeleton.Model.mem_eigenspace_iff_classical
#print axioms Bolza.PaperSkeleton.Model.exists_numbered_classical_basis
