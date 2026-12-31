/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThetaFamily.Dumbbell.Quotient

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.ThetaFamily.Dumbbell.PantsCuffCircle

open PaperSkeleton.Theta (Lengths Triple)
open ThetaFamily.Dumbbell.Cuffs ThetaFamily.Dumbbell.Quotient

variable (l : Lengths) (t : Triple) (i : Fin 3)

/-- The circle in the sewn quotient represented by the first end of cuff `i`. -/
def sewnCircle (u : AddCircle (l.val i)) : Dumbbell l t :=
  proj l t (endPoint l t i false u)

theorem sewnCircle_continuous : Continuous (sewnCircle l t i) :=
  (proj_quotient l t).continuous.comp (endPoint_continuous l t i false)

/-- The same cuff with its real arclength parameter. -/
def cuffTrace (s : ℝ) : Dumbbell l t :=
  sewnCircle l t i (s : AddCircle (l.val i))

theorem cuffTrace_continuous : Continuous (cuffTrace l t i) :=
  (sewnCircle_continuous l t i).comp (AddCircle.continuous_mk' (l.val i))

end Bolza.ThetaFamily.Dumbbell.PantsCuffCircle
