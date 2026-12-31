/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.TorusTwoHoledCutIndexedCompactPieces
public import Bolza.TorusTwoHoledCutIndexedCompression

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.TorusTwoHoledCutIndexedPieceCompression

open Set Topology PaperSkeleton.Model PaperSkeleton.Geodesics
open TorusTwoHoledCutIndexedCore TorusTwoHoledCutIndexedBands TorusTwoHoledCutIndexedHalfTubes
open TorusTwoHoledCutIndexedSides TorusTwoHoledCutIndexedCompactPieces
open TorusTwoHoledCutIndexedCompression

variable {X : Surface} {n : ℕ} {c : Fin n → SimpleGeodesic X}

private theorem same_side_of_preserved_half (A : Collars c) (k j : SideIndex A)
    {x y : X.carrier} (hx : x ∈ side A j) (hy : y ∈ side A j) :
    x ∈ side A k ↔ y ∈ side A k := by
  by_cases h : k = j
  · subst k
    exact ⟨fun _ => hy, fun _ => hx⟩
  · exact ⟨fun hx' => (Set.disjoint_left.mp (side_disjoint A h) hx' hx).elim,
      fun hy' => (Set.disjoint_left.mp (side_disjoint A h) hy' hy).elim⟩

private theorem compression_side_iff (A : Collars c) (k : SideIndex A)
    (E : clearAt A 0 ≃ₜ clearAt A 1)
    (h : ∀ x : clearAt A 0, (E x).val = x.val ∨ ∃ q : Fin n × Bool,
      x.val ∈ range (halfMap A (le_rfl : (0 : ℝ) ≤ 0) q) ∧
        (E x).val ∈ range (halfMap A (le_rfl : (0 : ℝ) ≤ 0) q))
    (x : clearAt A 0) : x.val ∈ side A k ↔ (E x).val ∈ side A k := by
  rcases h x with he | ⟨q, ⟨u, hu⟩, ⟨p, hp⟩⟩
  · rw [he]
  · have hx : x.val ∈ side A (owner A q) := by
      rw [← hu]
      exact halfMap_mem_side A q u
    have hy : (E x).val ∈ side A (owner A q) := by
      rw [← hp]
      exact halfMap_mem_side A q p
    exact same_side_of_preserved_half A k (owner A q) hx hy

private def liftSubset {Y : Type} [TopologicalSpace Y] {s t : Set Y} (h : s ⊆ t) :
    ((Subtype.val : t → Y) ⁻¹' s) ≃ₜ s where
  toFun x := ⟨x.val.val, x.property⟩
  invFun y := ⟨⟨y.val, h y.property⟩, y.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _
  continuous_invFun := (continuous_subtypeVal.subtype_mk _).subtype_mk _

private theorem piece_interior_subset_clearAt (A : Collars c) (k : SideIndex A) :
    interior (piece A k) ⊆ clearAt A 1 := by
  rw [piece_interior]
  exact inter_subset_right

/-- Restrict the collar compression to the actual side and its compact
truncation. The global map preserves the side labels. -/
theorem exists_piece_compressions (A : Collars c) :
    ∀ k : SideIndex A, Nonempty (↥(side A k) ≃ₜ ↥(interior (piece A k))) := by
  obtain ⟨E, hE⟩ := exists_compression A
  intro k
  let U : Set (clearAt A 0) := Subtype.val ⁻¹' side A k
  let V : Set (clearAt A 1) := Subtype.val ⁻¹' interior (piece A k)
  have he : E ⁻¹' V = U := by
    ext x
    change (E x).val ∈ interior (piece A k) ↔ x.val ∈ side A k
    rw [piece_interior]
    exact ⟨fun hx => (compression_side_iff A k E hE x).mpr hx.1,
      fun hx => ⟨(compression_side_iff A k E hE x).mp hx, (E x).property⟩⟩
  have hU : side A k ⊆ clearAt A 0 :=
    fun x hx => ((mem_side_iff A k x).mp hx).choose
  let e₁ : U ≃ₜ V := E.sets he.symm
  exact ⟨(liftSubset hU).symm.trans (e₁.trans (liftSubset (piece_interior_subset_clearAt A k)))⟩

theorem piece_connected (A : Collars c) (k : SideIndex A) : IsConnected (piece A k) := by
  obtain ⟨E⟩ := exists_piece_compressions A k
  letI sideConnected : ConnectedSpace (side A k) :=
    isConnected_iff_connectedSpace.mp (side_connected A k)
  have hInterior : IsConnected (interior (piece A k)) :=
    isConnected_iff_connectedSpace.mpr (E.surjective.connectedSpace E.continuous)
  exact hInterior.subset_closure interior_subset (piece_subset_closure_interior A k)

end Bolza.TorusTwoHoledCutIndexedPieceCompression
