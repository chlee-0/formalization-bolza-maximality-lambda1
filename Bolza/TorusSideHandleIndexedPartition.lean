/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.TorusTwoHoledCutIndexedCore
public import Bolza.TorusSideHandleCorePlacement
public import Bolza.TorusSideHandleBankCounts

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.TorusSideHandleIndexedPartition

open Set Topology PaperSkeleton.Model PaperSkeleton.Geodesics PaperSkeleton.ClosedGeodesicsLoops
open TorusTwoHoledCutIndexedCore TorusSideHandleCuffBanks TorusSideHandleCorePlacement
open TorusSideHandleSideLabels TorusSideHandleBankCounts

variable {X : Surface} {ξ : SimpleGeodesic X} {A : Collars (fun _ : Fin 1 => ξ)}

private theorem iUnion_fin_one {Y : Type*} (P : Fin 1 → Set Y) : (⋃ i, P i) = P 0 := by
  ext x
  constructor
  · intro h
    obtain ⟨i, hi⟩ := mem_iUnion.mp h
    exact (Subsingleton.elim i (0 : Fin 1)) ▸ hi
  · intro h
    exact mem_iUnion.mpr ⟨0, h⟩

/-- The open side labels partition the complement of the single cuff. -/
theorem side_cover (D : Core A) : (⋃ k, D.side k) = (range ξ.path)ᶜ := by
  rw [D.cover, iUnion_fin_one]

/-- The separating cuff gives exactly two open side labels. -/
theorem exists_two_indices (D : Core A) (hsep : ¬ IsPreconnected (range ξ.path)ᶜ) :
    ∃ i j : Fin D.count, i ≠ j ∧ ∀ k, k = i ∨ k = j := by
  obtain ⟨i, j, _, _, hij, _, _, _, _, hall⟩ :=
    exists_two_side_labels ξ hsep D.side (side_cover D) D.sideOpen D.sideConnected D.sideDisjoint
  exact ⟨i, j, hij, hall⟩

/-- Each of the two open sides has one incident bank. -/
theorem boundaryCount_eq_one (D : Core A) (hsep : ¬ IsPreconnected (range ξ.path)ᶜ)
    (k : Fin D.count) : boundaryCount D.incident k = 1 := by
  letI surfaceConnected : ConnectedSpace X.carrier :=
    (projection_surjective X).connectedSpace (projection_continuous X)
  obtain ⟨i, j, hij, _⟩ := exists_two_indices D hsep
  have hproper (l : Fin D.count) : D.side l ≠ univ := by
    intro hl
    have hsub : D.side l ⊆ (range ξ.path)ᶜ := side_cover D ▸ subset_iUnion D.side l
    have hm : ξ.path 0 ∈ D.side l := hl.symm ▸ mem_univ (ξ.path 0)
    exact (hsub hm) (mem_range_self 0)
  have hsurj : Function.Surjective D.incident := incident_surjective_of_frontiers D.side
    (fun q : Fin 1 × Bool => range ((fun _ : Fin 1 => ξ) q.1).path) D.incident D.sideOpen
    (fun l => (D.sideConnected l).nonempty) hproper D.sideFrontier
  exact boundary_fiber_card_one D.incident hij hsurj k

/-- A compact piece in the specified component is found by a bank anchor. -/
theorem exists_piece_subset_side (D : Core A) {x : X.carrier} (hx : x ∈ (range ξ.path)ᶜ) :
    ∃ k : Fin D.count, D.piece k ⊆ connectedComponentIn (range ξ.path)ᶜ x := by
  have hAmbient : ambient (A.chart 0) = (fun u => (A.chart 0 u).val) := rfl
  have hcover : (⋃ k, D.piece k) = (centralBand (A.chart 0))ᶜ := by
    simp only [D.compactCover, truncatedCore, iUnion_fin_one, centralBand, hAmbient]
  obtain ⟨k, _, _, hsub⟩ := exists_piece_in_component ξ (A.chart 0) (A.openTube 0)
    (A.centerTrace 0) D.piece hcover D.pieceConnected hx
  exact ⟨k, hsub⟩

end Bolza.TorusSideHandleIndexedPartition
