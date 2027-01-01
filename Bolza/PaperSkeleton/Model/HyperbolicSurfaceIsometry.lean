/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.Model.HyperbolicSurface
import Mathlib.Geometry.Manifold.Riemannian.PathELength

open Manifold
open scoped Bundle Manifold

namespace Bolza

local notation "Plane" => ℝ × ℝ
local notation "P" => 𝓘(ℝ, Plane)

/-- An isometry of hyperbolic surfaces preserves their Riemannian distance. -/
def Isometric (S T : HyperbolicSurface) : Prop :=
  ∃ e : S.carrier ≃ T.carrier, ∀ x y,
    riemannianEDist P (e x) (e y) = riemannianEDist P x y

end Bolza
