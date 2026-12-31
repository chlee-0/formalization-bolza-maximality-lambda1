/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThetaFamily.Symmetry.SignedDouble
public import Bolza.ThetaFamily.Symmetry.SignedCharts
public import Bolza.ThetaFamily.Symmetry.ClosedDoubleFamily
public import Bolza.ThetaFamily.Symmetry.ClosedDoubleTransfer

@[expose] public section

namespace Bolza.ThetaFamily.Symmetry.SurfaceSymmetries

open PaperSkeleton.Model (Isometric)
open PaperSkeleton.Theta (Lengths Triple permute)
open ThetaFamily.Symmetry.ClosedDoubleFamily (closedDoubleFamily)
open ThetaFamily.Symmetry.ClosedDoubleTransfer (closedDouble_isometric_of_chartIsometry)
open ThetaFamily.Symmetry.SignedCharts (locallyChartIsometric_of_pieces)
open ThetaFamily.Symmetry.SignedDouble (exists_signed_double_homeomorph)

/-- The surface half of ThetaSym for the actual closed genus-two doubles. -/
theorem closedDouble_signed_permutation (l : Lengths) (t : Triple)
    (σ : Equiv.Perm (Fin 3)) (s : ℝ) (hs : s = 1 ∨ s = -1) :
    Isometric (closedDoubleFamily l t).val
      (closedDoubleFamily (permute l σ) (fun i => s * t (σ i))).val := by
  obtain ⟨flip, m, E, F, hE, hF⟩ := exists_signed_double_homeomorph l t σ s hs
  exact closedDouble_isometric_of_chartIsometry l (permute l σ) t (fun i => s * t (σ i)) F
    (locallyChartIsometric_of_pieces F flip m E hE hF)

end Bolza.ThetaFamily.Symmetry.SurfaceSymmetries
