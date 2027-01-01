/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.Model.CanonicalBolza
import Bolza.PaperSkeleton.Model.HyperbolicSurfaceEigenvalue
import Bolza.PaperSkeleton.Model.HyperbolicSurfaceIsometry
import Bolza.PaperSkeleton.Model.SurfaceMaximality

namespace Bolza.PaperSkeleton.Model.HyperbolicSurfaceMaximality

/-- Maximality expressed on a surface with its bundled metric and orientation. -/
theorem maximality (S : HyperbolicSurface) :
    Bolza.lambda1 S ≤ Bolza.lambda1 bolza ∧
      (Bolza.lambda1 S = Bolza.lambda1 bolza ↔ Bolza.Isometric S bolza) :=
  SurfaceMaximality.allGenusMaximality S.curvature S.orientation

/-- The numerical enclosure for the bundled Bolza surface. -/
theorem bolzaEigenvalueBounds :
    3.83888721 < Bolza.lambda1 bolza ∧ Bolza.lambda1 bolza ≤ 3.83888726 :=
  SurfaceMaximality.bolzaEigenvalueBounds

end Bolza.PaperSkeleton.Model.HyperbolicSurfaceMaximality
