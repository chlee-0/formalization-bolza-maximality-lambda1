/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.TorusTwoHoledCutCoherentFaces
import all Bolza.TorusTwoHoledCutLabelledFan
public import Bolza.TorusSideHandleAffineSlots
import all Bolza.TorusSideHandleActualLeafTrace

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.TorusTwoHoledCutNumberedLeafReadout

open Set Topology Convexity PaperSkeleton.Model PaperSkeleton.Geodesics
open PaperSkeleton.BersDraft.CutMeshCellRealization
open TorusTwoHoledCutIndexedCore TorusTwoHoledCutCompatibleCore TorusTwoHoledCutMarkedClipping
open TorusTwoHoledCutLabelledFan TorusTwoHoledCutCoherentFaces TorusTwoHoledCutClosedLeaf
open TorusSideHandleAffineCompression TorusSideHandleClosedReadout
open TorusSideHandleActualLeafTrace (patchParam_eq_leafChart)
open scoped UpperHalfPlane

variable {X : Surface} {n : ℕ} {c : Fin n → SimpleGeodesic X} {A : Collars c}
variable {o : ℍ} {P : MarkedClipping c o} {d : ℕ} {C : CompatibleCore A}
variable {L : ClosedFaces C P d} {k : Fin C.core.count}

theorem sideMap_injective (q : SideFace L k) : Function.Injective (sideMap L k q) :=
  injective_of_cast (C := C) q.property (L.map q.val) (L.injective q.val)

/-- The side-handle affine parameters are the actual numbered leaf parameters. -/
theorem sideMap_affine_compression (H : Coherence L) (q : SideFace L k) :
    AffineFaceCompression C.core k (L.patch q.val) (sideMap L k q) := by
  intro t ht
  obtain ⟨h, hm⟩ := sideMap_open_formula H k q t ht
  have he := patchParam_eq_leafChart q.val (L.patch q.val)
    (H.vertices q.val).1 (H.vertices q.val).2.1 (H.vertices q.val).2.2 t
  have hp : X.projection (patchParam (L.patch q.val) t) ∈ C.core.side k := by rwa [he]
  refine ⟨hp, ?_⟩
  exact (congrArg (fun z : C.core.side k => (C.core.compress k z).val)
    (Subtype.ext (congrArg X.projection he))).trans hm.symm

theorem sideMap_readout (H : Coherence L) (q : SideFace L k)
    (F : C((C.core.piece k), X.carrier)) (hF : ExtendsInverseCompression C.core k F)
    (t : FaceDomain) :
    F (sideMap L k q t) = X.projection (patchParam (L.patch q.val) t) :=
  readout_eq_projection_patchParam _ _ (sideMap_affine_compression H q) F hF t

end Bolza.TorusTwoHoledCutNumberedLeafReadout
