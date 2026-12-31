/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutTopologyCutCore
import Bolza.PaperSkeleton.ClosedGeodesicsLoops
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutTopologySelfGluing

open Set Topology Model Geodesics ClosedGeodesicsLoops
open CutTopologyCuffCylinder CutTopologyTruncation CutTopologyBandClosure
open CutTopologyCoreFrontier CutTopologyCutCore CutTopologyComponentInterior

variable {X : Surface} {c : Fin 3 → SimpleGeodesic X} {A : CuffCollars c}

private theorem closedBand_subset_tube (A : CuffCollars c) (i : Fin 3) :
    closedBand A i ⊆ A.tube i := by
  rintro x ⟨u, _, rfl⟩
  exact (A.chart i u).property

private theorem core_band_boundary (A : CuffCollars c) (i : Fin 3)
    {x : X.carrier} (hx : x ∈ truncatedCore A) (hb : x ∈ closedBand A i) :
    ∃ s : Bool, x ∈ boundary A (i, s) := by
  have hf : x ∈ frontier (truncatedCore A) := by
    rw [truncatedCore, frontier_compl, frontier, (isOpen_iUnion (removedBand_open A)).interior_eq]
    exact ⟨closure_mono (subset_iUnion (removedBand A) i) (by rwa [closure_removedBand]), hx⟩
  rw [truncatedCore_frontier] at hf
  obtain ⟨⟨j, s⟩, hs⟩ := mem_iUnion.mp hf
  have hij : i = j := by
    by_contra hne
    obtain ⟨θ, hθ⟩ := hs
    exact Set.disjoint_left.mp (A.disjointTube hne) (closedBand_subset_tube A i hb)
      (hθ ▸ (A.chart j (signedRadius s, θ)).property)
  subst j
  exact ⟨s, hs⟩

private def otherPieces (C : CutCore A) (k : Fin C.count) : Set X.carrier :=
  ⋃ j : {j : Fin C.count // j ≠ k}, C.piece j.val

private def otherBands (A : CuffCollars c) (i : Fin 3) : Set X.carrier :=
  ⋃ j : {j : Fin 3 // j ≠ i}, closedBand A j.val

private theorem selfGluing_cover (C : CutCore A) (k : Fin C.count) (i : Fin 3)
    (x : X.carrier) :
    x ∈ C.piece k ∪ closedBand A i ∨ x ∈ otherPieces C k ∪ otherBands A i := by
  by_cases hx : x ∈ truncatedCore A
  · have h := hx
    rw [← C.piece_union] at h
    obtain ⟨j, hj⟩ := mem_iUnion.mp h
    by_cases he : j = k
    · exact Or.inl (Or.inl (he ▸ hj))
    · exact Or.inr (Or.inl (mem_iUnion.mpr ⟨⟨j, he⟩, hj⟩))
  · change ¬ x ∉ ⋃ j, removedBand A j at hx
    obtain ⟨j, hj⟩ := mem_iUnion.mp (not_not.mp hx)
    have hc : x ∈ closedBand A j := by
      rw [← closure_removedBand]
      exact subset_closure hj
    by_cases he : j = i
    · exact Or.inl (Or.inr (he ▸ hc))
    · exact Or.inr (Or.inr (mem_iUnion.mpr ⟨⟨j, he⟩, hc⟩))

private theorem selfGluing_disjoint (C : CutCore A) (k : Fin C.count) (i : Fin 3)
    (hinc : ∀ q : Fin 3 × Bool, C.incident q = k ↔ q.1 = i) :
    Disjoint (C.piece k ∪ closedBand A i) (otherPieces C k ∪ otherBands A i) := by
  apply Set.disjoint_left.mpr
  intro x hx hy
  rcases hx with hp | hb
  · rcases hy with hoth | hoth
    · obtain ⟨j, hj⟩ := mem_iUnion.mp hoth
      exact Set.disjoint_left.mp (C.piece_disjoint j.property) hj hp
    · obtain ⟨j, hj⟩ := mem_iUnion.mp hoth
      obtain ⟨s, hs⟩ := core_band_boundary A j.val (coreComponent_subset A (C.label k) hp) hj
      have hne : C.incident (j.val, s) ≠ k := fun he => j.property ((hinc _).mp he)
      exact Set.disjoint_left.mp (C.piece_disjoint hne) (C.boundary_subset_piece _ hs) hp
  · rcases hy with hoth | hoth
    · obtain ⟨j, hj⟩ := mem_iUnion.mp hoth
      obtain ⟨s, hs⟩ := core_band_boundary A i (coreComponent_subset A (C.label j.val) hj) hb
      have hpiece := C.boundary_subset_piece (i, s) hs
      rw [(hinc (i, s)).mpr rfl] at hpiece
      exact Set.disjoint_left.mp (C.piece_disjoint j.property) hj hpiece
    · obtain ⟨j, hj⟩ := mem_iUnion.mp hoth
      exact Set.disjoint_left.mp (A.disjointTube j.property) (closedBand_subset_tube A j.val hj)
        (closedBand_subset_tube A i hb)

/-- Restoring a cuff whose two signed copies exhaust a piece's boundary would
isolate that piece and its closed collar from the other two collars. -/
theorem no_isolated_self_gluing (C : CutCore A) (k : Fin C.count) (i : Fin 3)
    (hinc : ∀ q : Fin 3 × Bool, C.incident q = k ↔ q.1 = i) : False := by
  classical
  let S := C.piece k ∪ closedBand A i
  let T := otherPieces C k ∪ otherBands A i
  have hd : Disjoint S T := selfGluing_disjoint C k i hinc
  have he : Sᶜ = T := by
    ext x
    exact ⟨fun hx => (selfGluing_cover C k i x).resolve_left hx,
      fun hx hS => Set.disjoint_left.mp hd hS hx⟩
  have hT : IsClosed T := (isClosed_iUnion_of_finite fun (j : {j : Fin C.count // j ≠ k}) =>
      (C.piece_compact j.val).isClosed).union
    (isClosed_iUnion_of_finite fun (j : {j : Fin 3 // j ≠ i}) =>
      (closedBand_compact A j.val).isClosed)
  have hS : IsClosed S := (C.piece_compact k).isClosed.union (closedBand_compact A i).isClosed
  have hOpen : IsOpen S := isClosed_compl_iff.mp (he.symm ▸ hT)
  letI surfaceConnected : ConnectedSpace X.carrier :=
    (projection_surjective X).connectedSpace (projection_continuous X)
  have hAll : S = univ := IsClopen.eq_univ ⟨hS, hOpen⟩
    ((C.piece_connected k).nonempty.mono subset_union_left)
  obtain ⟨j, hj⟩ := exists_ne i
  let u : Radial × UnitAddCircle := (CutTopologyCuffCylinder.center, 0)
  have hb : ambientChart A j u ∈ closedBand A j :=
    ⟨u, by change |(0 : ℝ)| ≤ 1; norm_num, rfl⟩
  have hx : ambientChart A j u ∈ T := Or.inr (mem_iUnion.mpr ⟨⟨j, hj⟩, hb⟩)
  exact Set.disjoint_left.mp hd (hAll.symm ▸ mem_univ _) hx

end Bolza.PaperSkeleton.BersDraft.CutTopologySelfGluing
