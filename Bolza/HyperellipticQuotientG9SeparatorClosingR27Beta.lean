/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaPlacementClosed
import Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaCrossPartition
import Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaFourBankComparisonProof
import Bolza.TorusTwoHoledCutTwoMesh

set_option autoImplicit false

namespace Bolza.HyperellipticQuotientG9SeparatorClosingR27Beta

open PaperSkeleton.BersDraft.HighSystoleGeometryBetaPlacementClosed (betaFamilyNonempty_of_crossPartition)
open PaperSkeleton.BersDraft.HighSystoleGeometryBetaCrossPartition (crossPartitionLoop_of_mesh)
open PaperSkeleton.BersDraft.HighSystoleGeometryBetaFourBankComparisonProof (four_bank_comparison)
open TorusTwoHoledCutTwoMesh (twoCutMeshData)
open TorusTwoHoledGeomMinimum (BetaFamilyNonempty)

/-- The checked mesh and four-bank comparison supply the second disjoint family. -/
theorem beta_family_for_r27 : BetaFamilyNonempty :=
  betaFamilyNonempty_of_crossPartition (crossPartitionLoop_of_mesh twoCutMeshData four_bank_comparison)

end Bolza.HyperellipticQuotientG9SeparatorClosingR27Beta
