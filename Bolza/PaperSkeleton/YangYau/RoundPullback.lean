/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.YangYau.RoundSphereIdentification

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.YangYau.RoundPullback

open Bundle ComplexConjugate
open scoped ContDiff InnerProductSpace Manifold Topology TauCeti.ComplexManifold
open Model ThinPartFermi DegreeEnergyBase RoundSphereIdentification

/-- The projective chart scale converts to the unit sphere scale even
where the derivative of the pencil vanishes. -/
theorem conformalFactor (X : Surface) (p : X.carrier → OnePoint ℂ)
    (hp : ContMDiff 𝓘(ℝ, Plane) 𝓘(ℝ, ℂ) ∞ p) (b : X.carrier → ℝ)
    (hb : ∀ (x : X.carrier) (v w : TangentSpace 𝓘(ℝ, Plane) x),
      (conj ((show ℂ from mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, ℂ) p x v)) *
        (show ℂ from mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, ℂ) p x w)).re = b x * inner ℝ v w) :
    ConformalFactor X (diffeomorph ∘ p)
      (fun x => 4 * Real.pi * OnePoint.fubiniStudyDensity (chartAt ℂ (p x) (p x)) * b x) := by
  intro x v w
  rw [mfderiv_comp x (RoundSphereIdentification.smooth.mdifferentiableAt
    (by simp) (x := p x)) (hp.mdifferentiableAt (by simp) (x := x))]
  have hround := RoundSphereIdentification.inner_mfderiv (p x)
    (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, ℂ) p x v)
    (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, ℂ) p x w)
  exact hround.trans ((congrArg (fun r : ℝ =>
    4 * Real.pi * OnePoint.fubiniStudyDensity (chartAt ℂ (p x) (p x)) * r)
    (hb x v w)).trans (mul_assoc _ _ _).symm)

#print axioms conformalFactor

end Bolza.PaperSkeleton.YangYau.RoundPullback
