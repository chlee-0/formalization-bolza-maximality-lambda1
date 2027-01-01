/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.Model.BolzaSurfaceAttainment
import Bolza.PaperSkeleton.Model.HyperbolicSurfaceGenus

noncomputable section

namespace Bolza

/-- The Bolza surface with its canonical hyperbolic metric and orientation. -/
def bolza : HyperbolicSurface :=
  HyperbolicSurface.of BolzaSurface BolzaSurface.constantSectionalCurvature
    BolzaSurface.orientation

/-- The Bolza surface has genus two. -/
theorem bolza_hasGenusTwo : bolza.HasGenus 2 := BolzaSurface.hasGenusTwo

end Bolza
