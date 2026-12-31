/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Mathlib.Topology.UnitInterval
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Order.IntermediateValue

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsSectorGapConstancy

open Set

variable {I Z : Type} [Finite I]

private theorem constant_on_closed_cover
    (θ : I → unitInterval → unitInterval) (hθ : ∀ i, Continuous (θ i))
    (f : I → unitInterval → Z) (V : Set unitInterval) (hV : IsPreconnected V)
    (hcover : V ⊆ ⋃ i, range (θ i))
    (hagree : ∀ i j u v, θ i u = θ j v → f i u = f j v)
    (hconst : ∀ i u v, θ i u ∈ V → θ i v ∈ V → f i u = f i v)
    (i j : I) (u v : unitInterval) (hu : θ i u ∈ V) (hv : θ j v ∈ V) :
    f i u = f j v := by
  classical
  let near (k : I) := ∃ w, θ k w ∈ V ∧ f k w = f i u
  let A := ⋃ k : {k // near k}, range (θ k.val)
  let B := ⋃ k : {k // ¬ near k}, range (θ k.val)
  have hA : IsClosed A := isClosed_iUnion_of_finite fun k => (isCompact_range (hθ k.val)).isClosed
  have hB : IsClosed B := isClosed_iUnion_of_finite fun k => (isCompact_range (hθ k.val)).isClosed
  have hAB : V ⊆ A ∪ B := by
    intro x hx
    obtain ⟨k, hk⟩ := mem_iUnion.mp (hcover hx)
    by_cases h : near k
    · exact Or.inl (mem_iUnion.mpr ⟨⟨k, h⟩, hk⟩)
    · exact Or.inr (mem_iUnion.mpr ⟨⟨k, h⟩, hk⟩)
  have hempty : V ∩ (A ∩ B) = ∅ := by
    apply eq_empty_of_forall_notMem
    rintro x ⟨hx, hxA, hxB⟩
    obtain ⟨k, a, ha⟩ := mem_iUnion.mp hxA
    obtain ⟨l, b, hb⟩ := mem_iUnion.mp hxB
    obtain ⟨w, hw, he⟩ := k.property
    exact l.property ⟨b, hb.symm ▸ hx,
      (hagree k.val l.val a b (ha.trans hb.symm)).symm.trans
        ((hconst k.val a w (ha.symm ▸ hx) hw).trans he)⟩
  have hui : θ i u ∈ A := mem_iUnion.mpr ⟨⟨i, u, hu, rfl⟩, mem_range_self u⟩
  have hsub : V ⊆ A := by
    rcases isPreconnected_iff_subset_of_disjoint_closed.mp hV A B hA hB hAB hempty with h | h
    · exact h
    · have hbad : θ i u ∈ V ∩ (A ∩ B) := ⟨hu, hui, h hu⟩
      rw [hempty] at hbad
      exact (notMem_empty _ hbad).elim
  obtain ⟨k, a, ha⟩ := mem_iUnion.mp (hsub hv)
  obtain ⟨w, hw, he⟩ := k.property
  exact he.symm.trans ((hconst k.val w a hw (ha.symm ▸ hv)).trans (hagree k.val j a v ha))

/-- A monotone compression is constant on the interval between two
points of one fibre. Sectorwise constancy extends across that interval. -/
theorem sector_value_fibre
    (θ : I → unitInterval → unitInterval) (hθ : ∀ i, Continuous (θ i))
    (f : I → unitInterval → Z) (hcover : ∀ x, ∃ i u, θ i u = x)
    (hagree : ∀ i j u v, θ i u = θ j v → f i u = f j v)
    (φ : unitInterval → unitInterval) (hφ : Monotone φ)
    (hconst : ∀ i u v, φ (θ i u) = φ (θ i v) → f i u = f i v)
    (i j : I) (u v : unitInterval) (he : φ (θ i u) = φ (θ j v)) :
    f i u = f j v := by
  have ordered (i j : I) (u v : unitInterval) (hle : θ i u ≤ θ j v)
      (he : φ (θ i u) = φ (θ j v)) : f i u = f j v := by
    let V := Icc (θ i u) (θ j v)
    have hmem (x : unitInterval) (hx : x ∈ V) : φ x = φ (θ i u) :=
      le_antisymm ((hφ hx.2).trans_eq he.symm) (hφ hx.1)
    exact constant_on_closed_cover θ hθ f V isPreconnected_Icc
      (fun x _ => by
        obtain ⟨k, w, hw⟩ := hcover x
        exact mem_iUnion.mpr ⟨k, w, hw⟩)
      hagree (fun k a b ha hb => hconst k a b ((hmem _ ha).trans (hmem _ hb).symm))
      i j u v ⟨le_rfl, hle⟩ ⟨hle, le_rfl⟩
  rcases le_total (θ i u) (θ j v) with hle | hle
  · exact ordered i j u v hle he
  · exact (ordered j i v u hle he.symm).symm

end Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsSectorGapConstancy
