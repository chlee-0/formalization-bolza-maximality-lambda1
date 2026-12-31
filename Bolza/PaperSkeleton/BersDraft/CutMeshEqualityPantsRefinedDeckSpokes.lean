/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsRefinedFanSlots
public import Bolza.PaperSkeleton.BersDraft.CutTopologyPairedSpokes
import Bolza.PaperSkeleton.BersDraft.CutMeshExistCorners

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsRefinedDeckSpokes

open Set Model Geodesics
open CutMeshClosedFan CutMeshFaceFibres CutMeshFaceSlots CutMeshPolygonMarks
open CutMeshExistCorners CutMeshTriangleBoundary
open CutMeshEqualityPantsNativeEdgeRefinement CutMeshEqualityPantsNativeRefinementBoundary
open CutTopologyCuffAxes CutTopologyCuffCylinder CutTopologyPairedSpokes
open ThinPartBisectorMeasure ThinPartNativeDirichlet ThinPartFanMeasure
open scoped UpperHalfPlane

variable {X : Surface} {c : Fin 3 → SimpleGeodesic X}
variable {A : CuffAxes c} {D : CuffCollars c} {x : ℍ}

theorem refined_slot_spoke_subset (P : MarkedPolygonFamily A D x) (q : FanFace P)
    (i : Fin 3) (n : ℕ) {a b : ℍ}
    (he : s(a, b) ∈ edgePairs n (faceCorner P q i) (faceCorner P q (i + 1))) :
    spoke a b ⊆ faceSlot P q i := by
  intro z hz
  change z ∈ spoke (faceCorner P q i) (faceCorner P q (i + 1))
  rw [← edgePairs_cover n]
  exact ⟨a, b, he, hz⟩

theorem deck_spoke_of_cell_endpoints (X : Surface) (x : ℍ) (g : X.group) {a b : ℍ}
    (ha : a ∈ cell X.group x) (hb : b ∈ cell X.group x)
    (hga : (g : ℍ ≃ᵢ ℍ) a ∈ cell X.group x)
    (hgb : (g : ℍ ≃ᵢ ℍ) b ∈ cell X.group x) :
    (g : ℍ ≃ᵢ ℍ) '' spoke a b = spoke ((g : ℍ ≃ᵢ ℍ) a) ((g : ℍ ≃ᵢ ℍ) b) := by
  by_cases hg : g = 1
  · subst g
    change id '' spoke a b = spoke a b
    exact image_id _
  · let G : ℍ ≃ᵢ ℍ := g
    let k : X.group := g⁻¹
    have hk : k ≠ 1 := fun h => hg (inv_eq_one.mp h)
    have hA : a ∈ cellOverlap X.group x k :=
      ⟨ha, G a, hga, G.symm_apply_apply a⟩
    have hB : b ∈ cellOverlap X.group x k :=
      ⟨hb, G b, hgb, G.symm_apply_apply b⟩
    exact overlap_spoke_paired X x k hk hA hB

/-- A deck map between closed parent slots transports each closed
subspoke, even when its endpoints are on the parent rim. -/
theorem deck_spoke_on_slot (P : MarkedPolygonFamily A D x)
    {q r : FanFace P} {i j : Fin 3} (g : X.group)
    (h : (g : ℍ ≃ᵢ ℍ) '' faceSlot P q i = faceSlot P r j)
    {a b : ℍ} (ha : a ∈ faceSlot P q i) (hb : b ∈ faceSlot P q i) :
    (g : ℍ ≃ᵢ ℍ) '' spoke a b = spoke ((g : ℍ ≃ᵢ ℍ) a) ((g : ℍ ≃ᵢ ℍ) b) := by
  have hcell (s : FanFace P) (l : Fin 3) {w : ℍ} (hw : w ∈ faceSlot P s l) :
      w ∈ cell X.group x :=
    faceLift_mem_cell P s ⟨w, faceSlot_subset_faceDomain P s l hw⟩
  exact deck_spoke_of_cell_endpoints X x g (hcell q i ha) (hcell q i hb)
    (hcell r j (h.le (mem_image_of_mem (g : ℍ ≃ᵢ ℍ) ha)))
    (hcell r j (h.le (mem_image_of_mem (g : ℍ ≃ᵢ ℍ) hb)))

theorem deck_openSpoke_of_spoke_image (g : ℍ ≃ᵢ ℍ) {a b : ℍ} (hne : a ≠ b)
    (h : g '' spoke a b = spoke (g a) (g b)) :
    g '' openSpoke a b = openSpoke (g a) (g b) := by
  rw [openSpoke_eq_sdiff hne, openSpoke_eq_sdiff (g.injective.ne hne),
    Set.image_sdiff g.injective, h, image_pair]

end Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsRefinedDeckSpokes
