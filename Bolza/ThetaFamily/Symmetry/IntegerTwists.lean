/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThetaFamily.Symmetry.ClosedDoubleTransfer
public import Bolza.ThetaFamily.Symmetry.ClosedDoubleFamily
public import Bolza.ThetaFamily.Symmetry.PeriodCharts
public import Bolza.ThetaFamily.Symmetry.PeriodHomeomorph

@[expose] public section

namespace Bolza.ThetaFamily.Symmetry.IntegerTwists

open PaperSkeleton.Model
open PaperSkeleton.Theta (Lengths Triple)
open ThetaFamily.CuffCircle
open ThetaFamily.Double
open ThetaFamily.OrbitSurface.ConcreteAtlas
open ThetaFamily.Symmetry.ClosedDoubleTransfer
open ThetaFamily.Symmetry.ClosedDoubleFamily (closedDoubleFamily)
open ThetaFamily.Symmetry.PeriodCharts
open ThetaFamily.Symmetry.PeriodHomeomorph

/-- An integer multitwist leaves the unmarked closed double isometric. -/
theorem closedDouble_integer_twist (l : Lengths) (t : Triple) (n : Fin 3 → ℤ) :
    Isometric (closedDoubleFamily l t).val
      (closedDoubleFamily l (fun i => t i - (n i : ℝ) * l.val i)).val := by
  let H := thetaHexagon l
  let u : Triple := fun i => t i - (n i : ℝ) * l.val i
  have hp (i : Fin 3) : period H i = l.val i := period_eq l.val l.property i
  have hu : u = fun i => t i - (n i : ℝ) * period H i := by
    funext i
    change t i - (n i : ℝ) * l.val i = t i - (n i : ℝ) * period H i
    rw [hp]
  have h : ∀ i x, paired H t i x = paired H u i x := by
    rw [hu]
    exact paired_sub_period H t n
  exact closedDouble_isometric_of_chartIsometry l l t u (pairingHomeomorph h)
    (locallyChartIsometric_of_incl (pairingHomeomorph h) (pairingHomeomorph_incl h))

end Bolza.ThetaFamily.Symmetry.IntegerTwists
