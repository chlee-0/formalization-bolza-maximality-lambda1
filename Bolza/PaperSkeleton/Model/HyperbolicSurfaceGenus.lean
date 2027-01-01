/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.Model.HyperbolicSurface
import Bolza.PaperSkeleton.Model.SurfaceGenus

namespace Bolza

/-- The carrier has genus `g` in the finite CW formulation. -/
abbrev HyperbolicSurface.HasGenus (S : HyperbolicSurface) (g : ℕ) : Prop :=
  Bolza.HasGenus S.carrier g

end Bolza
