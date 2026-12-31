/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.SurfaceTheta.Geometry
public import Bolza.ThetaFamily.Symmetry.IntegerTwists
public import Bolza.ThetaFamily.Symmetry.SurfaceSymmetries

@[expose] public section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.SurfaceTheta.DoubleTrial.ClosedDoubleGeometry

open Model (GenusTwo Isometric)
open Theta (Lengths ThetaDecomposition Triple)
open Geometry (SurfaceGeometry)
open ThetaFamily.Symmetry.ClosedDoubleFamily (closedDoubleFamily)
open ThetaFamily.Symmetry.IntegerTwists (closedDouble_integer_twist)
open ThetaFamily.Symmetry.SurfaceSymmetries (closedDouble_signed_permutation)

/-- A supplied theta-decomposed surface is intrinsically isometric to a closed double
with the same labelled cuff lengths and some twist triple. -/
abbrev ClosedDoubleRealize : Prop :=
  ∀ (X : GenusTwo) (l : Lengths), Nonempty (ThetaDecomposition X l) →
    ∃ t : Triple, Isometric X.val (closedDoubleFamily l t).val

/-- The closed-double geometry follows from realization and the proved G3i isometries. -/
theorem surfaceGeometry_closedDouble (realize : ClosedDoubleRealize) :
    SurfaceGeometry closedDoubleFamily :=
  { realize := realize
    integer_twists := closedDouble_integer_twist
    symmetry := closedDouble_signed_permutation }

end Bolza.PaperSkeleton.SurfaceTheta.DoubleTrial.ClosedDoubleGeometry
