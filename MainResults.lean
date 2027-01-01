/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.Model.HyperbolicSurfaceMaximality

namespace Bolza

/-- Among closed, connected, oriented hyperbolic surfaces of genus two, the Bolza surface
has the largest first positive Laplace eigenvalue, and it is the only maximizer up to
isometry. This is `allGenusMaximality` restricted to genus two. -/
theorem genusTwoMaximality (S : HyperbolicSurface) (_h : S.HasGenus 2) :
    lambda1 S ≤ lambda1 bolza ∧ (lambda1 S = lambda1 bolza ↔ Isometric S bolza) :=
  PaperSkeleton.Model.HyperbolicSurfaceMaximality.maximality S

/-- The same bound and rigidity hold for closed, connected, oriented hyperbolic surfaces
of every genus. -/
theorem allGenusMaximality (S : HyperbolicSurface) :
    lambda1 S ≤ lambda1 bolza ∧ (lambda1 S = lambda1 bolza ↔ Isometric S bolza) :=
  PaperSkeleton.Model.HyperbolicSurfaceMaximality.maximality S

/-- The numerical enclosure for the first positive Laplace eigenvalue of the Bolza surface. -/
theorem bolzaEigenvalueBounds :
    3.83888721 < lambda1 bolza ∧ lambda1 bolza ≤ 3.83888726 :=
  PaperSkeleton.Model.HyperbolicSurfaceMaximality.bolzaEigenvalueBounds

end Bolza

#print axioms Bolza.genusTwoMaximality
#print axioms Bolza.allGenusMaximality
#print axioms Bolza.bolzaEigenvalueBounds
