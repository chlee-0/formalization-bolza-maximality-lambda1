/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.SmoothHyperbolicQuotient

/-!
# Closed oriented hyperbolic surfaces are in the quotient model

`Model.Surface` presents a surface as an oriented quotient of the upper
half-plane. The theorem in this file shows that this presentation loses no
surface. A compact connected smooth surface with a Riemannian metric of
constant curvature `-1` and an orientation is isometric to the carrier of some
`Model.Surface`.

The orientation is a continuous alternating 2-form that vanishes nowhere.
-/

open Bundle CovariantDerivative Manifold
open scoped ContDiff Manifold

noncomputable section

namespace Bolza.PaperSkeleton.Model

open ThinPartFermi (Plane)

local notation "P" => 𝓘(ℝ, Plane)

/-- A compact connected oriented surface of constant curvature `-1` is
isometric to a surface in the quotient model. -/
theorem exists_isometric_surface
    {N : Type} [TopologicalSpace N] [ChartedSpace Plane N] [IsManifold P ∞ N]
    [T2Space N] [CompactSpace N] [ConnectedSpace N]
    (g : ContMDiffRiemannianMetric P ∞ Plane (fun x : N => TangentSpace P x))
    (hg : letI : RiemannianBundle (fun x : N => TangentSpace P x) := ⟨g.toRiemannianMetric⟩
      (leviCivitaConnection P N).HasConstantSectionalCurvature
        (isMetricCompatible_leviCivitaConnection P) (-1))
    (Ω : ∀ x : N, TangentSpace P x →ₗ[ℝ] TangentSpace P x →ₗ[ℝ] ℝ)
    (hc : Continuous (ThinPartSourceOrientation.formEvaluation Ω))
    (ha : ∀ x v, Ω x v v = 0) (hn : ∀ x, Ω x ≠ 0) :
    letI : RiemannianBundle (fun x : N => TangentSpace P x) := ⟨g.toRiemannianMetric⟩
    ∃ X : Surface, Nonempty (TauCeti.RiemannianIsometry P P X.carrier N) := by
  obtain ⟨x₀⟩ := (inferInstance : Nonempty N)
  exact SmoothHyperbolicQuotient.exists_surface g x₀ hg Ω hc ha hn

end Bolza.PaperSkeleton.Model

#print axioms Bolza.PaperSkeleton.Model.exists_isometric_surface
