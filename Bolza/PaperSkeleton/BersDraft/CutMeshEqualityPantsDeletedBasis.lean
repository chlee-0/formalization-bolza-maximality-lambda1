/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Mathlib.Topology.Connected.Clopen
public import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.Constructions.SumProd

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsDeletedBasis

open Set Function Topology

/-- Open neighborhoods with a preconnected complement of the marked point. -/
def DeletedBasisAt {X : Type} [TopologicalSpace X] (x : X) : Prop :=
  ∀ N : Set X, IsOpen N → x ∈ N →
    ∃ W : Set X, IsOpen W ∧ x ∈ W ∧ W ⊆ N ∧ IsPreconnected (W \ {x})

theorem of_openEmbedding {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} (hf : IsOpenEmbedding f) {x : X} (hx : DeletedBasisAt (f x)) :
    DeletedBasisAt x := by
  intro N hN hxN
  obtain ⟨W, hW, hxW, hsub, hconn⟩ := hx (f '' N) (hf.isOpenMap _ hN) ⟨x, hxN, rfl⟩
  refine ⟨f ⁻¹' W, hW.preimage hf.continuous, hxW, ?_, ?_⟩
  · intro p hp
    obtain ⟨q, hq, he⟩ := hsub hp
    exact hf.injective he ▸ hq
  · apply hf.isEmbedding.isInducing.isPreconnected_image.mp
    have he : f '' (f ⁻¹' W \ {x}) = W \ {f x} := by
      ext p
      constructor
      · rintro ⟨q, ⟨hq, hqx⟩, rfl⟩
        exact ⟨hq, fun h => hqx (mem_singleton_iff.mpr (hf.injective (mem_singleton_iff.mp h)))⟩
      · intro hp
        obtain ⟨q, _, rfl⟩ := hsub hp.1
        exact ⟨q, ⟨hp.1, fun h => hp.2 (mem_singleton_iff.mpr
          (congrArg f (mem_singleton_iff.mp h)))⟩, rfl⟩
    rwa [he]

theorem to_openEmbedding {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} (hf : IsOpenEmbedding f) {x : X} (hx : DeletedBasisAt x) :
    DeletedBasisAt (f x) := by
  intro N hN hxN
  obtain ⟨W, hW, hxW, hsub, hconn⟩ := hx (f ⁻¹' N) (hN.preimage hf.continuous) hxN
  refine ⟨f '' W, hf.isOpenMap _ hW, ⟨x, hxW, rfl⟩, image_subset_iff.mpr hsub, ?_⟩
  have he : f '' W \ {f x} = f '' (W \ {x}) := by
    ext p
    constructor
    · rintro ⟨⟨q, hq, rfl⟩, hp⟩
      exact ⟨q, ⟨hq, fun h => hp (mem_singleton_iff.mpr
        (congrArg f (mem_singleton_iff.mp h)))⟩, rfl⟩
    · rintro ⟨q, ⟨hq, hqx⟩, rfl⟩
      exact ⟨⟨q, hq, rfl⟩, fun h => hqx
        (mem_singleton_iff.mpr (hf.injective (mem_singleton_iff.mp h)))⟩
  rw [he]
  exact hconn.image _ hf.continuous.continuousOn

/-- Shrink first to exclude the other points of a finite exceptional set. -/
theorem DeletedBasisAt.finite_exceptional {X : Type} [TopologicalSpace X] [T2Space X]
    {x : X} (hx : DeletedBasisAt x) {D : Set X} (hD : D.Finite) (hxD : x ∈ D)
    (N : Set X) (hN : IsOpen N) (hxN : x ∈ N) :
    ∃ W : Set X, IsOpen W ∧ x ∈ W ∧ W ⊆ N ∧ IsPreconnected (W \ D) := by
  let N' := N ∩ (D \ {x})ᶜ
  have hN' : IsOpen N' := hN.inter ((hD.subset Set.sdiff_subset).isClosed.isOpen_compl)
  have hxN' : x ∈ N' := ⟨hxN, fun h => h.2 (mem_singleton x)⟩
  obtain ⟨W, hW, hxW, hsub, hconn⟩ := hx N' hN' hxN'
  have he : W \ D = W \ {x} := by
    ext y
    constructor
    · rintro ⟨hy, hyD⟩
      exact ⟨hy, fun hyx => hyD ((mem_singleton_iff.mp hyx).symm ▸ hxD)⟩
    · rintro ⟨hy, hyx⟩
      exact ⟨hy, fun hyD => (hsub hy).2 ⟨hyD, hyx⟩⟩
  refine ⟨W, hW, hxW, fun y hy => (hsub hy).1, ?_⟩
  rw [he]
  exact hconn

end Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsDeletedBasis
