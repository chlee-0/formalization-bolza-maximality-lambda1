/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.Model.Uniformization

open Bundle CovariantDerivative Manifold
open scoped ContDiff Manifold

noncomputable section

namespace Bolza.PaperSkeleton.Model

open ThinPartFermi (Plane)

local notation "P" => 𝓘(ℝ, Plane)

variable {M N : Type} [TopologicalSpace M] [ChartedSpace Plane M] [IsManifold P ∞ M]
    [TopologicalSpace N] [ChartedSpace Plane N] [IsManifold P ∞ N]
    [RiemannianBundle (fun x : M => TangentSpace P x)]
    [RiemannianBundle (fun x : N => TangentSpace P x)]

private theorem distance_le_of_smooth_isometry (e : TauCeti.RiemannianIsometry P P M N)
    (x y : M) :
    riemannianEDist P (e x) (e y) ≤ riemannianEDist P x y := by
  have hs : ContMDiff P P 1 e := e.toDiffeomorph.contMDiff.of_le (by simp)
  simpa using TauCeti.Manifold.riemannianEDist_le_mul hs (C := 1) one_ne_zero
    (fun z v => by simp [e.norm_mfderiv]) x y

/-- Smooth metric preservation in both directions preserves intrinsic distance. -/
theorem distance_eq_of_smooth_isometry (e : TauCeti.RiemannianIsometry P P M N)
    (x y : M) :
    riemannianEDist P (e x) (e y) = riemannianEDist P x y := by
  apply le_antisymm (distance_le_of_smooth_isometry e x y)
  simpa only [e.symm_apply_apply] using distance_le_of_smooth_isometry e.symm (e x) (e y)

end Bolza.PaperSkeleton.Model
