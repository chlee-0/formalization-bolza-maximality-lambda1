/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutTopologyComponentInterior
public import Bolza.PaperSkeleton.BersDraft.CutTopologyCollarHomeomorph
public import Mathlib.SetTheory.Cardinal.NatCard
import Bolza.PaperSkeleton.BersDraft.CutTopologyPantsCounts

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutTopologyCutCore

open Set Topology Model Geodesics CutTopologyCuffCylinder CutTopologyTruncation
open CutTopologyCoreComponents CutTopologyCoreFrontier CutTopologyCoreLocal
open CutTopologyComponentInterior CutTopologyCollarHomeomorph CutTopologyPantsCounts
open scoped BigOperators

variable {X : Surface} {c : Fin 3 → SimpleGeodesic X}

def cuffComplement (c : Fin 3 → SimpleGeodesic X) : Set X.carrier :=
  (⋃ i, range (c i).path)ᶜ

/-- A finite labelling of the actual core components and the collar compression. -/
structure CutCore (A : CuffCollars c) where
  count : ℕ
  label : Fin count ≃ ConnectedComponents (truncatedCore A)
  compression : cuffComplement c ≃ₜ interior (truncatedCore A)

theorem exists_cutCore (A : CuffCollars c) : Nonempty (CutCore A) := by
  letI componentsFinite : Finite (ConnectedComponents (truncatedCore A)) := finite_coreComponents A
  obtain ⟨e⟩ := cuffComplement_homeomorph_coreInterior A
  exact ⟨⟨_, (Finite.equivFin (ConnectedComponents (truncatedCore A))).symm, e⟩⟩

namespace CutCore

variable {A : CuffCollars c}

def piece (C : CutCore A) (k : Fin C.count) : Set X.carrier := coreComponent A (C.label k)

def interior (C : CutCore A) (k : Fin C.count) : Set X.carrier :=
  C.piece k ∩ _root_.interior (truncatedCore A)

def incident (C : CutCore A) (q : Fin 3 × Bool) : Fin C.count :=
  C.label.symm (CutTopologyCoreComponents.incident A q)

def boundaryCount (C : CutCore A) (k : Fin C.count) : ℕ :=
  Nat.card {q : Fin 3 × Bool // C.incident q = k}

theorem boundaryCount_sum (C : CutCore A) : (∑ k, C.boundaryCount k) = 6 :=
  boundary_count_sum C.incident

theorem piece_compact (C : CutCore A) (k : Fin C.count) : IsCompact (C.piece k) :=
  coreComponent_compact A (C.label k)

theorem piece_connected (C : CutCore A) (k : Fin C.count) : IsConnected (C.piece k) :=
  coreComponent_connected A (C.label k)

theorem interior_connected (C : CutCore A) (k : Fin C.count) : IsConnected (C.interior k) :=
  coreComponent_interior_connected A (C.label k)

theorem interior_open (C : CutCore A) (k : Fin C.count) : IsOpen (C.interior k) :=
  coreComponent_interior_open A (C.label k)

theorem piece_disjoint (C : CutCore A) : Pairwise (fun i j => Disjoint (C.piece i) (C.piece j)) :=
  fun _ _ h => coreComponent_pairwise_disjoint A (C.label.injective.ne h)

theorem piece_union (C : CutCore A) : (⋃ k, C.piece k) = truncatedCore A := by
  unfold piece
  rw [C.label.surjective.iUnion_comp, coreComponent_union]

theorem boundary_subset_piece (C : CutCore A) (q : Fin 3 × Bool) :
    boundary A q ⊆ C.piece (C.incident q) := by
  unfold piece incident
  rw [Equiv.apply_symm_apply]
  exact boundary_subset_coreComponent A q

theorem piece_sdiff_interior (C : CutCore A) (k : Fin C.count) :
    C.piece k \ C.interior k = ⋃ q : {q : Fin 3 × Bool // C.incident q = k}, boundary A q.val := by
  refine Set.Subset.antisymm ?_ ?_
  · rintro x ⟨hp, hnot⟩
    have hx : x ∈ frontier (truncatedCore A) :=
      ⟨subset_closure (coreComponent_subset A (C.label k) hp), fun hi => hnot ⟨hp, hi⟩⟩
    rw [truncatedCore_frontier] at hx
    obtain ⟨q, hq⟩ := mem_iUnion.mp hx
    have hqk : C.incident q = k := by
      by_contra hne
      exact Set.disjoint_left.mp (C.piece_disjoint hne) (C.boundary_subset_piece q hq) hp
    exact mem_iUnion.mpr ⟨⟨q, hqk⟩, hq⟩
  · intro x hx
    obtain ⟨q, hq⟩ := mem_iUnion.mp hx
    have hp : x ∈ C.piece k := by
      have hpiece := C.boundary_subset_piece q.val hq
      rw [q.property] at hpiece
      exact hpiece
    have hf : x ∈ frontier (truncatedCore A) := by
      rw [truncatedCore_frontier]
      exact mem_iUnion.mpr ⟨q.val, hq⟩
    exact ⟨hp, fun hi => hf.2 hi.2⟩

end CutCore

end Bolza.PaperSkeleton.BersDraft.CutTopologyCutCore
