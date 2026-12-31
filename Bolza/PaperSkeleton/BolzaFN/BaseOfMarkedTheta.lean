/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.BolzaFN.Base
import Bolza.PaperSkeleton.BersDraft.ClosedDoubleRealize

set_option autoImplicit false

namespace Bolza.PaperSkeleton.BolzaFN.BaseOfMarkedTheta

open BersDraft.ClosedDoubleRealize (closedDoubleRealize)
open Model (GenusTwo Isometric)
open Reference (BolzaWitness surface)
open Theta (ThetaDecomposition)

/-- The equal-cuff cut can be realized at the reference by marked sewing. -/
theorem equalCuffs_of_cut {B : BolzaWitness} (X : GenusTwo)
    (hB : Isometric (surface B) X.val) (hcut : Nonempty (ThetaDecomposition X lengths)) :
    EqualCuffs B :=
  BolzaFN.equalCuffs_of_cut X hB hcut closedDoubleRealize

end Bolza.PaperSkeleton.BolzaFN.BaseOfMarkedTheta
