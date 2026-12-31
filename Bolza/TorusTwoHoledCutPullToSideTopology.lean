/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.TorusTwoHoledCutNativeFanCoverage

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.TorusTwoHoledCutPullToSideTopology

open Set Topology
open PaperSkeleton.Model PaperSkeleton.Geodesics
open TorusTwoHoledCutIndexedCore TorusTwoHoledCutNativeFanCoverage

variable {X : Surface} {n : ℕ} {c : Fin n → SimpleGeodesic X} {A : Collars c}
variable {D : Core A} {k : Fin D.count}

/-- Compress into the compact piece, with image its open interior. -/
def embedInterior (D : Core A) (k : Fin D.count) (x : D.side k) : D.piece k :=
  inclusion interior_subset (D.compress k x)

private theorem embedInterior_isOpenMap (D : Core A) (k : Fin D.count) :
    IsOpenMap (embedInterior D k) := by
  intro V hV
  have he : (Subtype.val : D.piece k → X.carrier) '' (embedInterior D k '' V) =
      (Subtype.val : interior (D.piece k) → X.carrier) '' (D.compress k '' V) := by
    simp only [image_image, Function.comp_def, embedInterior] <;> rfl
  have h : IsOpen ((Subtype.val : D.piece k → X.carrier) '' (embedInterior D k '' V)) := by
    rw [he]
    exact isOpen_interior.isOpenMap_subtype_val _ ((D.compress k).isOpenMap _ hV)
  simpa only [preimage_image_eq _ Subtype.val_injective] using
    h.preimage (continuous_subtype_val : Continuous (Subtype.val : D.piece k → X.carrier))

theorem pullToSide_eq_image (D : Core A) (k : Fin D.count) (U : Set (D.piece k)) :
    pullToSide D k U = (Subtype.val : D.side k → X.carrier) '' (embedInterior D k ⁻¹' U) := by
  ext x
  constructor
  · rintro ⟨hx, u, hu, he⟩
    have he' : u = embedInterior D k ⟨x, hx⟩ := Subtype.ext he
    rw [he'] at hu
    exact ⟨⟨x, hx⟩, hu, rfl⟩
  · rintro ⟨⟨x, hx⟩, hu, rfl⟩
    exact ⟨hx, embedInterior D k ⟨x, hx⟩, hu, rfl⟩

theorem pullToSide_isOpen {U : Set (D.piece k)} (hU : IsOpen U) :
    IsOpen (pullToSide D k U) := by
  rw [pullToSide_eq_image]
  exact (D.sideOpen k).isOpenMap_subtype_val _
    (hU.preimage ((continuous_inclusion interior_subset).comp (D.compress k).continuous))

theorem pullToSide_closure (U : Set (D.piece k)) :
    pullToSide D k (closure U) ⊆ closure (pullToSide D k U) := by
  rw [pullToSide_eq_image, pullToSide_eq_image]
  exact (image_mono (embedInterior_isOpenMap D k).preimage_closure_subset_closure_preimage).trans
    (image_closure_subset_closure_image continuous_subtype_val)

end Bolza.TorusTwoHoledCutPullToSideTopology
