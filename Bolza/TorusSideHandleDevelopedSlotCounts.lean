/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutMeshExistTriangleGerm
public import Bolza.ThinPartTriangleSquare
import all Bolza.PaperSkeleton.BersDraft.CutMeshExistSlotGerms
import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsNativeEdgeSupport

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.TorusSideHandleDevelopedSlotCounts

open Set Filter Topology
open PaperSkeleton.BersDraft.CutMeshExistSlotGerms
open PaperSkeleton.BersDraft.CutMeshExistTriangleGerm
open PaperSkeleton.BersDraft.CutMeshExistSlotHeight
open PaperSkeleton.BersDraft.CutMeshExistSlotHalves
open PaperSkeleton.BersDraft.CutMeshTriangleBoundary
open PaperSkeleton.BersDraft.CutMeshEqualityPantsNativeEdgeSupport (openSpoke_subset_spoke)
open ThinPartTriangleSquare ThinPartFanTriangles ThinPartNativeHalfspaces
open scoped UpperHalfPlane

private def incidentEquiv {ι : Type} (apex : ι → ℍ) {x y w : ℍ} (hw : w ∈ openSpoke x y) :
    ι ≃ {i : ι // w ∈ triangle x y (apex i)} where
  toFun i := ⟨i, (triangle_spokes x y (apex i)).1 (openSpoke_subset_spoke x y hw)⟩
  invFun i := i.val
  left_inv _ := rfl
  right_inv i := Subtype.ext (show i.val = i.val from rfl)

/-- A full neighborhood of an open edge point contains exactly two
slots after the incident triangles have been developed on one edge. -/
theorem developed_interior_slot_count {ι : Type} [Finite ι]
    {x y w : ℍ} (hxy : x ≠ y) (hw : w ∈ openSpoke x y) (apex : ι → ℍ)
    (hdet : ∀ i, determinant x y (apex i) ≠ 0)
    (hdis : Pairwise fun i j => Disjoint (interior (triangle x y (apex i))) (interior (triangle x y (apex j))))
    (hcover : (⋃ i, triangle x y (apex i)) ∈ 𝓝 w) : Nat.card ι = 2 := by
  rw [Nat.card_congr (incidentEquiv apex hw)]
  exact incident_card_two (fun i => (triangle_compact x y (apex i)).isClosed) hcover hdis
    (fun i => triangleSide x y (apex i.val))
    (fun i => triangle_germ_at_openSpoke (hdet i.val) hw) (openSpoke_mem_closure_strictHalf hxy hw)

private theorem developed_flag_eq_bank {ι : Type} {x y w : ℍ} (hxy : x ≠ y)
    (hw : w ∈ openSpoke x y) (apex : ι → ℍ) (hdet : ∀ i, determinant x y (apex i) ≠ 0)
    (b : Bool) (hbank : ∀ᶠ z in 𝓝 w, ∀ i,
      z ∈ triangle x y (apex i) → z ∈ closedHalf (edgeHeight x y ∘ coordinates) b) (i : ι) :
    triangleSide x y (apex i) = b := by
  let side := triangleSide x y (apex i)
  have hnear := openSpoke_mem_closure_strictHalf hxy hw side
  obtain ⟨z, ⟨hz, hg⟩, hs⟩ :=
    (mem_closure_iff_nhds.mp hnear) _ (hbank.and (triangle_germ_at_openSpoke (hdet i) hw))
  exact closedHalf_label hs (hz i (interior_subset (hg.2.mpr hs)))

/-- At a bank, all developed slots lie on the same side locally.
Disjoint interiors force the nonempty incidence fibre to have size one. -/
theorem developed_bank_slot_count {ι : Type} [Nonempty ι]
    {x y w : ℍ} (hxy : x ≠ y) (hw : w ∈ openSpoke x y) (apex : ι → ℍ)
    (hdet : ∀ i, determinant x y (apex i) ≠ 0)
    (hdis : Pairwise fun i j => Disjoint (interior (triangle x y (apex i))) (interior (triangle x y (apex j))))
    (b : Bool) (hbank : ∀ᶠ z in 𝓝 w, ∀ i,
      z ∈ triangle x y (apex i) → z ∈ closedHalf (edgeHeight x y ∘ coordinates) b) :
    Nat.card ι = 1 := by
  let E := incidentEquiv apex hw
  have hs : Function.Injective (fun i : {i : ι // w ∈ triangle x y (apex i)} =>
      triangleSide x y (apex i.val)) :=
    incident_side_injective hdis _
      (fun i => (triangle_germ_at_openSpoke (hdet i.val) hw).mono (fun _ h => h.2))
      (openSpoke_mem_closure_strictHalf hxy hw)
  apply Nat.card_eq_one_iff_unique.mpr
  exact ⟨⟨fun i j => E.injective (hs ((developed_flag_eq_bank hxy hw apex hdet b hbank i).trans
    (developed_flag_eq_bank hxy hw apex hdet b hbank j).symm))⟩, inferInstance⟩

end Bolza.TorusSideHandleDevelopedSlotCounts
