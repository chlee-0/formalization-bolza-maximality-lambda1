/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThetaFamily.Dumbbell.Cuffs
public import Bolza.ThetaFamily.DoubleAtlasCuffAxis

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.ThetaFamily.Dumbbell.EndAxes

open HyperbolicPants.Gluing
open PaperSkeleton.Theta (Lengths)
open ThetaFamily.DoubleAtlasCuffAxis
open ThetaFamily.Dumbbell.Cuffs

abbrev EndHexagon (l : Lengths) (i : Fin 3) (e : Bool) :=
  hexagon l (endSide i e)

abbrev EndAxis (l : Lengths) (i : Fin 3) (e : Bool) :=
  CuffAxis (EndHexagon l i e) (endCuff i e)

abbrev EndLine (l : Lengths) (i : Fin 3) (e : Bool) :=
  (EndHexagon l i e).line (cuffIndex (endCuff i e))

end Bolza.ThetaFamily.Dumbbell.EndAxes
