/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.SpectralTrace.EigenfunctionMultiplierDisk
import Mathlib.Analysis.Calculus.ContDiff.Comp

@[expose] public section

namespace Bolza.SpectralTrace.EigenRegularityComplex

open MeasureTheory Metric
open scoped ContDiff UpperHalfPlane

/-- Complexification preserves the representative, equivariance, and the literal DL3 hypotheses. -/
theorem lift_of_real {Γ : Type*} [SMul Γ ℍ] {u f : ℍ → ℝ} {e : ℝ} {r : ℂ}
    (hr : (e : ℂ) = 1 / 4 + r ^ 2)
    (hf : ContDiffOn ℝ ∞ (f ∘ UpperHalfPlane.ofComplex) UpperHalfPlane.upperHalfPlaneSet)
    (ha : f =ᵐ[(volume : Measure ℍ)] u)
    (hd : ∀ (γ : Γ) (z : ℍ), f (γ • z) = f z)
    (hp : ∀ z : ℍ, TauCeti.UpperHalfPlane.hyperbolicLaplacian (fun w => (f w : ℂ)) z =
      (e : ℂ) * (f z : ℂ)) :
    ∃ g : ℍ → ℂ,
      g =ᵐ[(volume : Measure ℍ)] (fun z => (u z : ℂ)) ∧
      (∀ (γ : Γ) (z : ℍ), g (γ • z) = g z) ∧
      ContDiffOn ℝ 2 (EigenfunctionMultiplierDisk.upperCoordinates g)
        UpperHalfPlane.upperHalfPlaneSet ∧
      ∀ (z : ℍ) (R : ℝ) (w : ℍ), w ∈ ball z R →
        TauCeti.UpperHalfPlane.hyperbolicLaplacian g w = (1 / 4 + r ^ 2) * g w := by
  have hfC : ContDiffOn ℝ 2 (EigenfunctionMultiplierDisk.upperCoordinates
      (fun z => (f z : ℂ))) UpperHalfPlane.upperHalfPlaneSet :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn (hf.of_le (by simp))
  refine ⟨fun z => (f z : ℂ), ha.mono (fun _ hz => congrArg Complex.ofReal hz),
    fun γ z => congrArg Complex.ofReal (hd γ z), hfC, fun _ _ w _ => ?_⟩
  simpa only [hr] using hp w

end Bolza.SpectralTrace.EigenRegularityComplex
