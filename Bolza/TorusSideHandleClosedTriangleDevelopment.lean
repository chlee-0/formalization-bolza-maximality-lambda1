/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.TorusSideHandleSlotTriangles
import all Bolza.TorusSideHandleSlotTriangles
import Bolza.PaperSkeleton.BersDraft.CutMeshExistNativeSimplex
import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsTriangleCoordinates

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.TorusSideHandleClosedTriangleDevelopment

open Set Topology PaperSkeleton.Model
open PaperSkeleton.BersDraft.CutMeshCellRealization
open PaperSkeleton.BersDraft.CutMeshExistNativeSimplex
open PaperSkeleton.BersDraft.CutMeshEqualityPantsTriangleCoordinates (positiveWeights_dense)
open ThinPartTriangleSquare ThinPartFanTriangles
open TorusSideHandleSlotDevelopment TorusSideHandleSlotTriangles
open TorusSideHandleTriangleSigns TorusSideHandleTriangleTransport
open scoped UpperHalfPlane

private theorem closure_interior_nativeTriangle {x y z : ℍ} (hd : determinant x y z ≠ 0) :
    closure (interior (triangle x y z)) = triangle x y z := by
  refine le_antisymm (closure_minimal interior_subset (triangle_compact x y z).isClosed) ?_
  intro w hw
  let H := nativeSimplexChart x y z hd
  obtain ⟨t, ht⟩ := H.surjective ⟨w, hw⟩
  let L (s : FaceDomain) : ℍ := (H s).val
  have hL : Continuous L := continuous_subtypeVal.comp H.continuous
  have him : L '' positiveWeights ⊆ interior (triangle x y z) := by
    rintro _ ⟨s, hs, rfl⟩
    exact (nativeSimplexChart_interior x y z hd s).mpr hs
  exact closure_mono him (image_closure_subset_closure_image hL
    ⟨t, positiveWeights_dense t, congrArg (fun u : triangle x y z => u.val) ht⟩)

theorem deck_image_closed_triangle (X : Surface) (g : X.group) {x y z : ℍ}
    (hd : determinant x y z ≠ 0) :
    (g : ℍ ≃ᵢ ℍ) '' triangle x y z =
      triangle ((g : ℍ ≃ᵢ ℍ) x) ((g : ℍ ≃ᵢ ℍ) y) ((g : ℍ ≃ᵢ ℍ) z) := by
  let H : ℍ ≃ₜ ℍ := (g : ℍ ≃ᵢ ℍ).toHomeomorph
  change H '' triangle x y z = _
  rw [← closure_interior_nativeTriangle hd, H.image_closure,
    ← closure_interior_nativeTriangle (determinant_deck_ne X g hd)]
  congr 1
  ext u
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact (mem_interior_deck_triangle_iff X g hd).mpr hv
  · intro hu
    let v := H.symm u
    have he := H.apply_symm_apply u
    refine ⟨v, (mem_interior_deck_triangle_iff X g hd).mp ?_, he⟩
    change H v ∈ interior (triangle (H x) (H y) (H z))
    rwa [he]

/-- The closed developed patch agrees with the triangle whose first
two vertices are the common edge. -/
theorem slot_closed_triangle_eq {X : Surface} {E : EdgeDomain ≃ₜ EdgeDomain}
    {V : Fin 3 → ℍ} {i : Fin 3} {x y : ℍ} (S : SlotDevelopment X E V i x y)
    (hd : determinant (V 0) (V 1) (V 2) ≠ 0) :
    (S.motion : ℍ ≃ᵢ ℍ) '' triangle (V 0) (V 1) (V 2) = triangle x y S.apex := by
  rw [deck_image_closed_triangle X S.motion hd, triangle_common_edge S]

end Bolza.TorusSideHandleClosedTriangleDevelopment
