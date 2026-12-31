/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.HyperbolicPolygons.Coordinates
public import Bolza.ThinPartFermi
import all Bolza.ThetaFamily.Dumbbell.DistortionFermiRadial

public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.IntegratedChart.AC0070FermiDistance

open ThinPartFermi (lift)

/-- The ambient distance formula for signed Fermi coordinates, with angle
measured in periods. -/
theorem cosh_dist_fermi (ell r s θ η : ℝ) :
    Real.cosh (dist (lift ell (r, θ)) (lift ell (s, η))) =
      Real.cosh (r - s) + Real.cosh r * Real.cosh s * (Real.cosh (ell * (θ - η)) - 1) :=
  ThetaFamily.Dumbbell.DistortionFermiRadial.cosh_dist_fermi ell r s θ η

#print axioms cosh_dist_fermi

end Bolza.PaperSkeleton.IntegratedChart.AC0070FermiDistance
