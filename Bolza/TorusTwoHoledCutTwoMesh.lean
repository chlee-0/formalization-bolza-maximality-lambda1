/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.TorusTwoHoledCutMeshEuler
public import Bolza.TorusTwoHoledGeomDoubleCutClosed
public import Bolza.TorusTwoHoledGeomClippedFanCompletion

@[expose] public section
set_option autoImplicit false

namespace Bolza.TorusTwoHoledCutTwoMesh

open TorusTwoHoledCutMeshEuler
open TorusTwoHoledGeomAffineDoubleCut TorusTwoHoledGeomClippedFanCompletion
open TorusTwoHoledGeomClippedSewingFromBanks TorusTwoHoledGeomDoubleCutClosed

/-- The checked two-cuff bank and angle supplier gives the compact mesh
and its capped Euler parity on the same realized cells. -/
theorem twoCutMeshData : TwoCutMeshData :=
  twoCutMeshData_of_affine_fans (affineFansInCollars_of_clipped_sewing
    (twoCuffClippedSewing_of_banks_and_angles twoCuffBanksAndAngles))

end Bolza.TorusTwoHoledCutTwoMesh
