/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutMeshExistSlotGerms
import Mathlib.SetTheory.Cardinal.NatCard

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsNativeHalfCount

open Set Filter Topology
open CutMeshExistSlotHalves

variable {Y ι : Type*} [TopologicalSpace Y]
variable {T : ι → Set Y} {w : Y} {f : Y → ℝ}

private theorem mem_one_closedHalf (y : Y) (b c : Bool) (hne : b ≠ c) :
    y ∈ closedHalf f b ∨ y ∈ closedHalf f c := by
  cases b <;> cases c
  · exact (hne rfl).elim
  · exact le_total (f y) 0
  · exact le_total 0 (f y)
  · exact (hne rfl).elim

private theorem same_side_of_no_neighborhood
    (hno : (⋃ i, T i) ∉ 𝓝 w) (side : {i // w ∈ T i} → Bool)
    (hlocal : ∀ i : {i // w ∈ T i}, ∀ᶠ y in 𝓝 w,
      y ∈ T i.val ↔ y ∈ closedHalf f (side i))
    (i j : {i // w ∈ T i}) : side i = side j := by
  by_contra hne
  apply hno
  filter_upwards [hlocal i, hlocal j] with y hi hj
  rcases mem_one_closedHalf (f := f) y (side i) (side j) hne with hb | hb
  · exact mem_iUnion.mpr ⟨i.val, hi.mpr hb⟩
  · exact mem_iUnion.mpr ⟨j.val, hj.mpr hb⟩

/-- If the union has no full neighborhood at the edge point, all
incident half-cells occupy the same side. Disjoint interiors then
give exactly one incident cell when at least one is present. -/
theorem incident_card_one_of_no_neighborhood
    (i₀ : {i // w ∈ T i}) (hno : (⋃ i, T i) ∉ 𝓝 w)
    (hdis : Pairwise (fun i j => Disjoint (interior (T i)) (interior (T j))))
    (side : {i // w ∈ T i} → Bool)
    (hlocal : ∀ i : {i // w ∈ T i}, ∀ᶠ y in 𝓝 w,
      (y ∈ T i.val ↔ y ∈ closedHalf f (side i)) ∧
      (y ∈ interior (T i.val) ↔ y ∈ strictHalf f (side i)))
    (hnear : ∀ b, w ∈ closure (strictHalf f b)) : Nat.card {i // w ∈ T i} = 1 := by
  have hs := same_side_of_no_neighborhood hno side (fun i => (hlocal i).mono fun _ h => h.1)
  have huniq (j : {i // w ∈ T i}) : j = i₀ := by
    by_contra hne
    have hne' : j.val ≠ i₀.val := fun h => hne (Subtype.ext h)
    obtain ⟨y, ⟨hj, hi⟩, hy⟩ :=
      (mem_closure_iff_nhds.mp (hnear (side j))) _ ((hlocal j).and (hlocal i₀))
    exact Set.disjoint_left.mp (hdis hne') (hj.2.mpr hy) (hi.2.mpr (hs j i₀ ▸ hy))
  let e : {i // w ∈ T i} ≃ Unit :=
    ⟨fun _ => (), fun _ => i₀, fun j => (huniq j).symm, fun u => Subsingleton.elim _ u⟩
  exact (Nat.card_congr e).trans (by simp [Nat.card_eq_fintype_card])

end Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsNativeHalfCount
