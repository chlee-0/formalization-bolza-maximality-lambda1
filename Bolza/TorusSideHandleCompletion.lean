/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.BersDraft.CutMeshExistOrientedSingleCut
import Bolza.TorusSideHandleUpstream

noncomputable section
set_option autoImplicit false

namespace Bolza.TorusSideHandleCompletion

/-- Each component of the complement of a separating geodesic has
a handle geodesic, from the winding-one loop on its realized cut. -/
theorem sideInteriorNonempty : TorusOneHoledCut.SideInteriorNonempty :=
  TorusSideHandleUpstream.sideInteriorNonempty_of_oriented_mesh
    PaperSkeleton.BersDraft.CutMeshExistOrientedSingleCut.orientedSingleCuffMeshInput

end Bolza.TorusSideHandleCompletion
