/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Mathlib.Topology.ClusterPt
public import Mathlib.SetTheory.Cardinal.Finite
public import Bolza.PaperSkeleton.BersDraft.CutMeshExistSlotHalves
import Mathlib.Data.Fintype.Card
import Mathlib.Order.Filter.Finite

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshExistSlotGerms

open Set Filter Topology
open CutMeshExistSlotHalves

variable {Y : Type*} [TopologicalSpace Y]

private theorem closedHalf_label {f : Y → ℝ} {y : Y} {a b : Bool}
    (ha : y ∈ strictHalf f a) (hb : y ∈ closedHalf f b) : a = b := by
  cases a <;> cases b
  · rfl
  · exact (not_lt_of_ge (show 0 ≤ f y from hb) (show f y < 0 from ha)).elim
  · exact (not_lt_of_ge (show f y ≤ 0 from hb) (show 0 < f y from ha)).elim
  · rfl

variable {ι : Type*} {T : ι → Set Y} {w : Y} {f : Y → ℝ}

private theorem eventually_incident [Finite ι] (hclosed : ∀ i, IsClosed (T i)) :
    ∀ᶠ y in 𝓝 w, ∀ i, y ∈ T i → w ∈ T i := by
  apply Filter.eventually_all.mpr
  intro i
  by_cases hw : w ∈ T i
  · exact Eventually.of_forall fun _ _ => hw
  · filter_upwards [(hclosed i).isOpen_compl.mem_nhds hw] with y hy hyt
    exact (hy hyt).elim

private theorem exists_incident_side [Finite ι] (hclosed : ∀ i, IsClosed (T i))
    (hcover : (⋃ i, T i) ∈ 𝓝 w) (side : {i // w ∈ T i} → Bool)
    (hlocal : ∀ i : {i // w ∈ T i}, ∀ᶠ y in 𝓝 w, y ∈ T i.val ↔ y ∈ closedHalf f (side i))
    (b : Bool) (hnear : w ∈ closure (strictHalf f b)) :
    ∃ i, side i = b := by
  have hl := Filter.eventually_all.mpr hlocal
  have hc : ∀ᶠ y in 𝓝 w, y ∈ (⋃ i, T i) := hcover
  have he : ∀ᶠ y in 𝓝 w, y ∈ (⋃ i, T i) ∧
      (∀ i, y ∈ T i → w ∈ T i) ∧
      (∀ i : {i // w ∈ T i}, y ∈ T i.val ↔ y ∈ closedHalf f (side i)) :=
    hc.and ((eventually_incident hclosed).and hl)
  obtain ⟨y, ⟨hy, hI, hL⟩, hyb⟩ := (mem_closure_iff_nhds.mp hnear) _ he
  obtain ⟨i, hiy⟩ := mem_iUnion.mp hy
  let j : {i // w ∈ T i} := ⟨i, hI i hiy⟩
  exact ⟨j, (closedHalf_label hyb ((hL j).mp hiy)).symm⟩

private theorem incident_side_injective
    (hdis : Pairwise (fun i j => Disjoint (interior (T i)) (interior (T j))))
    (side : {i // w ∈ T i} → Bool)
    (hlocal : ∀ i : {i // w ∈ T i}, ∀ᶠ y in 𝓝 w,
      y ∈ interior (T i.val) ↔ y ∈ strictHalf f (side i))
    (hnear : ∀ b, w ∈ closure (strictHalf f b)) : Function.Injective side := by
  intro i j he
  by_contra hne
  have hinj : i.val ≠ j.val := fun h => hne (Subtype.ext h)
  obtain ⟨y, ⟨hi, hj⟩, hy⟩ := (mem_closure_iff_nhds.mp (hnear (side i)))
    _ ((hlocal i).and (hlocal j))
  exact Set.disjoint_left.mp (hdis hinj) (hi.mpr hy) (hj.mpr (he ▸ hy))

/-- A finite closed cover of a neighborhood has two incident cells when
each incident cell occupies one closed half of the neighborhood and
the strict halves belong to the corresponding open cells. -/
theorem incident_card_two [Finite ι] (hclosed : ∀ i, IsClosed (T i))
    (hcover : (⋃ i, T i) ∈ 𝓝 w)
    (hdis : Pairwise (fun i j => Disjoint (interior (T i)) (interior (T j))))
    (side : {i // w ∈ T i} → Bool)
    (hlocal : ∀ i : {i // w ∈ T i}, ∀ᶠ y in 𝓝 w,
      (y ∈ T i.val ↔ y ∈ closedHalf f (side i)) ∧
      (y ∈ interior (T i.val) ↔ y ∈ strictHalf f (side i)))
    (hnear : ∀ b, w ∈ closure (strictHalf f b)) : Nat.card {i // w ∈ T i} = 2 := by
  let e := Equiv.ofBijective side
    ⟨incident_side_injective hdis side (fun i => (hlocal i).mono fun _ h => h.2) hnear,
      fun b => exists_incident_side hclosed hcover side
        (fun i => (hlocal i).mono fun _ h => h.1) b (hnear b)⟩
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_bool]

end Bolza.PaperSkeleton.BersDraft.CutMeshExistSlotGerms
