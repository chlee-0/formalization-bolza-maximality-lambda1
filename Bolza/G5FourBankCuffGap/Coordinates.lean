/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaFourBankChambers
public import Bolza.CutMeshPlanarNormalCircleChords
public import Bolza.CutMeshPlanarNormalMarkedCircle

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.G5FourBankCuffGap.Coordinates

open PaperSkeleton.Model PaperSkeleton.Geodesics
open PaperSkeleton.BersDraft
open TorusTwoHoledCutMeshCore HighSystoleGeometryBetaFourBankChambers
open CutMeshPlanarNormalMarkedCircle CutMeshPlanarNormalCircleChords

variable {S : GenusTwo} {c₀ α : SimpleGeodesic S.val} {D : Pieces c₀ α} {k : Fin D.count}
variable {T : PieceMesh D k} {removed : Finset (Fin T.e)}

abbrev bandLeft (B : FourBankChambers T removed) (i : ForestLabel T removed) : ℂ :=
  roundPoint (circleMidpoint T.cells B.disk B.rim (B.left i))

abbrev bandRight (B : FourBankChambers T removed) (i : ForestLabel T removed) : ℂ :=
  roundPoint (circleMidpoint T.cells B.disk B.rim (B.right i))

end Bolza.G5FourBankCuffGap.Coordinates
