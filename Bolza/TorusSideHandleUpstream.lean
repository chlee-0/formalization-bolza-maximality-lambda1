/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.TorusSideHandleAssembly
import Bolza.TorusSideHandleLoopWitness

noncomputable section
set_option autoImplicit false

namespace Bolza.TorusSideHandleUpstream

open Set PaperSkeleton.Model PaperSkeleton.Geodesics
open PaperSkeleton.BersDraft.HighSystoleSeparating
open TorusSideHandleRelativeMap TorusSideHandleSignedSlots TorusSideHandleFaceRamps

/-- The geometric supplier for the actual side, with the orientations of
its realized slots. The triangulation and its compatibility with the
frontier are properties of the single-cuff cut. -/
def OrientedSingleCuffMeshInput : Prop :=
  ∀ (X : GenusTwo) (ξ : SimpleGeodesic X.val), Separating (X := X) ξ →
    ∀ x ∈ (range ξ.path)ᶜ,
      ∃ (S : SingleCuffCore X.val (connectedComponentIn (range ξ.path)ᶜ x))
        (O : SlotOrientation S.mesh) (direction : Fin S.f → ℤ),
        (∀ q, direction q ≠ 0) ∧
        ∀ q i, O.sign (q, i) = direction q * attachingDirection (S.realized.edgeParameter q i)

/-- The oriented single-cuff mesh supplies the original open-side
geodesics after constructing the winding-one loop and tightening it. -/
theorem sideInteriorNonempty_of_oriented_mesh (hmesh : OrientedSingleCuffMeshInput) :
    TorusOneHoledCut.SideInteriorNonempty := by
  apply TorusSideHandleAssembly.sideInteriorNonempty_of_upstream
  apply TorusSideHandleAssembly.sideLoopExistence_of_windingWitness
  intro X ξ hsep x hx
  obtain ⟨S, O, direction, hnz, hdir⟩ := hmesh X ξ hsep x hx
  exact TorusSideHandleLoopWitness.exists_side_winding_witness S O direction hnz hdir

end Bolza.TorusSideHandleUpstream
