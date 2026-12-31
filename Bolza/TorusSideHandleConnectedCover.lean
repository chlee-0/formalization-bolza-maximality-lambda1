/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutMeshBase
public import Mathlib.Topology.Connected.Clopen

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.TorusSideHandleConnectedCover

open Set Topology

/-- If a finite closed cover meets a connected set in every part,
and contacts give walks, then its index graph is connected. -/
theorem connected_of_closed_cover {Y : Type} [TopologicalSpace Y] {f : ℕ}
    (H : SimpleGraph (Fin f)) {U : Set Y} (hU : IsConnected U) (F : Fin f → Set Y)
    (hclosed : ∀ q, IsClosed (F q)) (hcover : U ⊆ ⋃ q, F q)
    (hmeets : ∀ q, (U ∩ F q).Nonempty)
    (hcontact : ∀ p q, (U ∩ (F p ∩ F q)).Nonempty → H.Reachable p q) :
    H.Connected := by
  classical
  obtain ⟨x, hx⟩ := hU.nonempty
  obtain ⟨root, hr⟩ := mem_iUnion.mp (hcover hx)
  suffices hroot : ∀ q, H.Reachable root q from
    { preconnected := fun p q => (hroot p).symm.trans (hroot q)
      nonempty := ⟨root⟩ }
  intro q
  let A := ⋃ p : {p : Fin f // H.Reachable root p}, F p.val
  let B := ⋃ p : {p : Fin f // ¬ H.Reachable root p}, F p.val
  have hA : IsClosed A := isClosed_iUnion_of_finite fun p => hclosed p.val
  have hB : IsClosed B := isClosed_iUnion_of_finite fun p => hclosed p.val
  have hu : U ⊆ A ∪ B := by
    intro y hy
    obtain ⟨p, hp⟩ := mem_iUnion.mp (hcover hy)
    by_cases h : H.Reachable root p
    · exact Or.inl (mem_iUnion.mpr ⟨⟨p, h⟩, hp⟩)
    · exact Or.inr (mem_iUnion.mpr ⟨⟨p, h⟩, hp⟩)
  have hd : U ∩ (A ∩ B) = ∅ := by
    apply eq_empty_of_forall_notMem
    rintro y ⟨hy, ha, hb⟩
    obtain ⟨p, hp⟩ := mem_iUnion.mp ha
    obtain ⟨r, hs⟩ := mem_iUnion.mp hb
    exact r.property (p.property.trans (hcontact p.val r.val ⟨y, hy, hp, hs⟩))
  rcases isPreconnected_iff_subset_of_disjoint_closed.mp hU.isPreconnected A B hA hB hu hd with huA | huB
  · obtain ⟨y, hy, hyq⟩ := hmeets q
    obtain ⟨p, hp⟩ := mem_iUnion.mp (huA hy)
    exact p.property.trans (hcontact p.val q ⟨y, hy, hp, hyq⟩)
  · obtain ⟨p, hp⟩ := mem_iUnion.mp (huB hx)
    exact (p.property (hcontact root p.val ⟨x, hx, hr, hp⟩)).elim

end Bolza.TorusSideHandleConnectedCover
