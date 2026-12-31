/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Mathlib.Topology.Connected.Basic
public import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Separation.Hausdorff

@[expose] public section
set_option autoImplicit false

namespace Bolza.G4AmbientBridgeDescent

open Set Filter Topology

variable {Y Z : Type*} [TopologicalSpace Y] [T2Space Y]
  [TopologicalSpace Z] [T2Space Z] {f : Y → Z} {K : Set Y}

private theorem interior_of_collision
    (hK : IsClosed K) (hboundary : InjOn f (frontier K))
    (hgap : Disjoint (f '' interior K) (f '' frontier K))
    {x y : Y} (hx : x ∈ K) (hy : y ∈ K) (hne : x ≠ y) (he : f x = f y) :
    x ∈ interior K := by
  by_contra hn
  have hx' : x ∈ frontier K := by
    rw [frontier, hK.closure_eq]
    exact ⟨hx, hn⟩
  by_cases hy' : y ∈ interior K
  · exact disjoint_left.mp hgap (mem_image_of_mem f hy') ⟨x, hx', he⟩
  · have hy'' : y ∈ frontier K := by
      rw [frontier, hK.closure_eq]
      exact ⟨hy, hy'⟩
    exact hne (hboundary hx' hy'' he)

private theorem open_interior_collisions (hf : Continuous f) (ho : IsOpenMap f) :
    IsOpen {x | x ∈ interior K ∧ ∃ y ∈ interior K, x ≠ y ∧ f x = f y} := by
  rw [isOpen_iff_mem_nhds]
  rintro x ⟨hx, y, hy, hne, he⟩
  obtain ⟨U, V, hU, hV, hxU, hyV, hUV⟩ := t2_separation hne
  let W := (U ∩ interior K) ∩ f ⁻¹' (f '' (V ∩ interior K))
  have hW : IsOpen W := (hU.inter isOpen_interior).inter
    ((ho _ (hV.inter isOpen_interior)).preimage hf)
  have hxW : x ∈ W := ⟨⟨hxU, hx⟩, y, ⟨hyV, hy⟩, he.symm⟩
  apply mem_of_superset (hW.mem_nhds hxW)
  rintro z ⟨⟨hzU, hz⟩, w, ⟨hwV, hw⟩, hzw⟩
  exact ⟨hz, w, hw, fun hz_eq => disjoint_left.mp hUV (hz_eq ▸ hzU) hwV, hzw.symm⟩

/-- A locally injective open map on a compact connected region is
injective there if its boundary embeds and the interior misses the
projected boundary. -/
theorem injOn_of_boundary_separation (hf : Continuous f) (ho : IsOpenMap f)
    (hK : IsCompact K) (hconn : IsPreconnected K) (hF : (frontier K).Nonempty)
    (hlocal : ∀ x ∈ K, ∃ U : Set Y, IsOpen U ∧ x ∈ U ∧ InjOn f U)
    (hboundary : InjOn f (frontier K))
    (hgap : Disjoint (f '' interior K) (f '' frontier K)) : InjOn f K := by
  classical
  let Bad : Set Y := {x | x ∈ interior K ∧ ∃ y ∈ interior K, x ≠ y ∧ f x = f y}
  have hBo : IsOpen Bad := open_interior_collisions hf ho
  choose U hU hUmem hUinj using fun x : K => hlocal x x.property
  let D : Set (Y × Y) := ⋃ x : K, U x ×ˢ U x
  have hD : IsOpen D := isOpen_iUnion fun x => (hU x).prod (hU x)
  let B : Set (Y × Y) := (K ×ˢ K) ∩ ({p | f p.1 = f p.2} ∩ Dᶜ)
  have hBc : IsCompact B := (hK.prod hK).inter_right
    ((isClosed_eq (hf.comp continuous_fst) (hf.comp continuous_snd)).inter hD.isClosed_compl)
  have hB : Prod.fst '' B = Bad := by
    ext x
    constructor
    · rintro ⟨⟨x, y⟩, ⟨⟨hx, hy⟩, he, hD'⟩, rfl⟩
      have hne : x ≠ y := by
        rintro rfl
        exact hD' (mem_iUnion.mpr ⟨⟨x, hx⟩, hUmem ⟨x, hx⟩, hUmem ⟨x, hx⟩⟩)
      exact ⟨interior_of_collision hK.isClosed hboundary hgap hx hy hne he,
        y, interior_of_collision hK.isClosed hboundary hgap hy hx hne.symm he.symm, hne, he⟩
    · rintro ⟨hx, y, hy, hne, he⟩
      refine ⟨(x, y), ⟨⟨interior_subset hx, interior_subset hy⟩, he, ?_⟩, rfl⟩
      intro ht
      obtain ⟨z, hxU, hyU⟩ := mem_iUnion.mp ht
      exact hne (hUinj z hxU hyU he)
  have hBc' : IsClosed Bad := hB ▸ (hBc.image continuous_fst).isClosed
  have hcover : K ⊆ Bad ∪ Badᶜ := by rw [union_compl_self]; exact subset_univ _
  have hmiss : K ⊆ Badᶜ := by
    rcases hconn.subset_or_subset hBo hBc'.isOpen_compl disjoint_compl_right hcover with h | h
    · obtain ⟨x, hx⟩ := hF
      have hx' : x ∈ K := frontier_subset_closure.trans hK.isClosed.closure_eq.subset hx
      have hx'' : x ∉ interior K := hx.2
      exact (hx'' (h hx').1).elim
    · exact h
  intro x hx y hy he
  by_contra hne
  have hne' : y ≠ x := fun h => hne h.symm
  exact hmiss hx ⟨interior_of_collision hK.isClosed hboundary hgap hx hy hne he,
    y, interior_of_collision hK.isClosed hboundary hgap hy hx hne' he.symm, hne, he⟩

end Bolza.G4AmbientBridgeDescent
