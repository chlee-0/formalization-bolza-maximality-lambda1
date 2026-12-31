/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThetaFamily.OrbitSurface.DoubleArea

@[expose] public section
noncomputable section

namespace Bolza.ThetaFamily.Symmetry.ClosedDoubleFamily

open PaperSkeleton.Model (GenusTwo)
open PaperSkeleton.Theta (Lengths Triple)
open ThetaFamily.OrbitSurface.ClosedDouble (closedDoubleSurface)
open ThetaFamily.OrbitSurface.DoubleArea (closedDouble_hasGenusTwo)

/-- The closed sewn double with its checked genus-two certificate. -/
def closedDoubleFamily (l : Lengths) (t : Triple) : GenusTwo :=
  ⟨closedDoubleSurface l t, closedDouble_hasGenusTwo l t⟩

end Bolza.ThetaFamily.Symmetry.ClosedDoubleFamily
