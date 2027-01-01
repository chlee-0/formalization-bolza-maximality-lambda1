/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.Model.HyperbolicSurface
import Bolza.PaperSkeleton.Model.SurfaceMaximality

open Bundle Manifold
open scoped ContDiff Manifold

noncomputable section

namespace Bolza

local notation "Plane" => ℝ × ℝ
local notation "P" => 𝓘(ℝ, Plane)

/-- The positive eigenvalues of the Laplace–Beltrami operator with the sign `-div grad`
and nonzero smooth eigenfunctions. -/
abbrev HyperbolicSurface.positiveEigenvalues (S : HyperbolicSurface) : Set ℝ :=
  letI : IsContMDiffRiemannianBundle P 1 Plane (fun x : S.carrier => TangentSpace P x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  PaperSkeleton.Model.positiveClassicalEigenvalues S.carrier

/-- The first positive eigenvalue of the Laplace–Beltrami operator with the sign
`-div grad`. See `lambda1_isLeast`. -/
abbrev lambda1 (S : HyperbolicSurface) : ℝ := firstEigenvalue S.carrier

/-- The infimum is attained by a positive eigenvalue with a smooth eigenfunction. -/
theorem lambda1_isLeast (S : HyperbolicSurface) : IsLeast S.positiveEigenvalues (lambda1 S) :=
  PaperSkeleton.Model.SurfaceMaximality.firstEigenvalue_isLeast S.curvature S.orientation

end Bolza
