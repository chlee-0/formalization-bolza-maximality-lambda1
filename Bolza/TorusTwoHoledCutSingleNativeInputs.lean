/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.TorusTwoHoledCutCoherentContacts
public import Bolza.TorusTwoHoledCutBankSegment
import Bolza.TorusSideHandleBankLocalCuff
import Bolza.TorusSideHandleNativeSlotImage
import Bolza.TorusSideHandleRootRadialContact
import Bolza.TorusSideHandleRootSides
import Bolza.TorusSideHandleRootVertexContact

@[expose] public section
set_option autoImplicit false

namespace Bolza.TorusTwoHoledCutSingleNativeInputs

open PaperSkeleton.Model PaperSkeleton.Geodesics
open TorusTwoHoledCutIndexedCore TorusTwoHoledCutMarkedClipping
open TorusTwoHoledCutCoarseSideTransport TorusTwoHoledCutBoundaryCornerSupport
open TorusTwoHoledCutCoherentSlotGeometry TorusTwoHoledCutBankSegment
open scoped UpperHalfPlane

variable {X : Surface} {c : Fin 1 → SimpleGeodesic X} {o : ℍ}

theorem coarse_transport (P : MarkedClipping c o) : CoarseSideTransport P := by
  apply coarse_side_transport_of_upstream P
  refine ⟨?_, ?_⟩
  · intro p r a u v ha hu hv he
    exact TorusSideHandleRootRadialContact.radial_contact_not_frontier P
      (q := p) (r := r) ha hu hv he
  · intro p r a b u v ha hb hu hv hvr he
    exact TorusSideHandleRootRadialContact.radial_contact_eq_ends P
      (q := p) (r := r) ha hb hu hv hvr he

theorem leaf_boundary_side (P : MarkedClipping c o) (d : ℕ) : OpenLeafBoundarySide P d := by
  intro q a b u he hu hb
  exact TorusSideHandleRootSides.leaf_open_boundary_side P q he hu hb

theorem coarse_vertex_avoids_side (P : MarkedClipping c o) : CoarseVertexAvoidsOpenSide P := by
  intro q r u v a b hu he hv
  exact TorusSideHandleRootVertexContact.root_vertex_avoids_projected_open_side P q r hu he hv

theorem native_slot_images (X : Surface) : NativeSlotImages X := by
  intro T i
  exact TorusSideHandleNativeSlotImage.nativeSlot_image_positiveWeights T i

theorem native_bank_half (A : Collars c) : NativeBankHalf A := by
  intro q x y w hne hw hproj
  exact TorusSideHandleBankLocalCuff.exists_indexed_native_bank_half A q hne hw hproj

end Bolza.TorusTwoHoledCutSingleNativeInputs
