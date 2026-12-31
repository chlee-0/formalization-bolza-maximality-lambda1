/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsActualClassification
import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsEndpointReadout

set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsFrontiers

open CutMeshSideData HyperellipticQuotientG4Cut
open CutMeshEqualityPantsActualClassification CutMeshEqualityPantsEndpointReadout

/-- The realized equality mesh has pants interior. -/
theorem coreMeshPantsClassification : CoreMeshPantsClassification :=
  coreMeshPantsClassification_of_endpoint actualMeshEndpointReadout

/-- The mesh cut gives the pants decomposition with its ordered
geodesics retained. -/
theorem traceCutStatement : TraceCutStatement :=
  traceCutStatement_of_endpoint actualMeshEndpointReadout

end Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsFrontiers
