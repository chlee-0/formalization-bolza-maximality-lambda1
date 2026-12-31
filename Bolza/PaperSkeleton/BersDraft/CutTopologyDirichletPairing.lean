/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutTopologyDirichletCuffs
public import Bolza.ThinPartCellSides

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutTopologyDirichletPairing

open Set Model Geodesics ClosedGeodesicsLoops ThinPartBisectorMeasure ThinPartCellSides
open scoped UpperHalfPlane Topology

variable {X : Surface}

/-- The inverse deck pairing carries the marked points of one closed side
to exactly the marked points of its paired side. The intersection also
handles the case where a segment of the cuff coincides with the side. -/
theorem cellOverlap_cuff_paired (c : Fin 3 → SimpleGeodesic X) (x : ℍ)
    (g : X.group) (i : Fin 3) :
    (g : ℍ ≃ᵢ ℍ).symm '' (cellOverlap X.group x g ∩ X.projection ⁻¹' range (c i).path) =
      cellOverlap X.group x g⁻¹ ∩ X.projection ⁻¹' range (c i).path := by
  let e : ℍ ≃ᵢ ℍ := g
  have hp (z : ℍ) : X.projection (e.symm z) = X.projection z :=
    projection_invariant X g⁻¹ z
  have hpair : e.symm '' cellOverlap X.group x g = cellOverlap X.group x g⁻¹ :=
    cellOverlap_paired X.group x g
  ext z
  constructor
  · rintro ⟨u, ⟨hu, hi⟩, rfl⟩
    refine ⟨hpair ▸ mem_image_of_mem e.symm hu, ?_⟩
    change X.projection (e.symm u) ∈ range (c i).path
    rw [hp]
    exact hi
  · rintro ⟨hz, hi⟩
    rw [← hpair] at hz
    obtain ⟨u, hu, rfl⟩ := hz
    have h : X.projection u ∈ range (c i).path := by
      rw [← hp u]
      exact hi
    exact ⟨u, ⟨hu, h⟩, rfl⟩

end Bolza.PaperSkeleton.BersDraft.CutTopologyDirichletPairing
