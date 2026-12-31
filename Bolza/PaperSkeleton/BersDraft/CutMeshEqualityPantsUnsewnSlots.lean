/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsPartialCut
public import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsSimplexSides
public import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsEdgeInterval
import Mathlib.Tactic.FinCases

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsUnsewnSlots

open Set Topology Function Convexity CutMeshBase CutMeshCellRealization
open CutMeshEqualityPantsDisk CutMeshEqualityPantsPartialCut
open CutMeshEqualityPantsSimplexSides CutMeshEqualityPantsEdgeInterval

variable {Y : Type} [TopologicalSpace Y] {v e f b : ℕ}
variable {K : CWComplex (univ : Set Y)} {M : SurfaceMesh v e f b}
variable {faces : Finset (Fin f)} {removed : Finset (Fin e)}

theorem sideParameter_injective (R : CellRealization K M) (p : Fin f) (i : Fin 3) :
    Injective (sideParameter R p i) :=
  (side_map_injective i).comp (R.edgeParameter p i).symm.injective

theorem reparameterized_interior (R : CellRealization K M) (p : Fin f) (i : Fin 3)
    {t : unitInterval} (h₀ : t ≠ 0) (h₁ : t ≠ 1) :
    (R.edgeParameter p i).symm (edgeInterval.symm t) ∈ positiveWeights := by
  rcases edge_positive_or_vertex ((R.edgeParameter p i).symm (edgeInterval.symm t)) with h | ⟨j, hj⟩
  · exact h
  · obtain ⟨l, hl⟩ := edge_homeomorph_vertex (R.edgeParameter p i) j
    have he := congrArg (fun x => edgeInterval (R.edgeParameter p i x)) hj
    rw [Homeomorph.apply_symm_apply, edgeInterval.apply_symm_apply, hl] at he
    fin_cases l
    · exact (h₀ (he.trans edgeInterval_single_zero)).elim
    · exact (h₁ (he.trans edgeInterval_single_one)).elim

theorem side_of_open_side {i j : Fin 3} {s t : EdgeDomain} (hs : s ∈ positiveWeights)
    (h : StdSimplex.map (sideCorner i) s = StdSimplex.map (sideCorner j) t) : i = j := by
  by_contra hne
  have hc : ∃ l : Fin 2, sideCorner i l = j + 2 := by
    fin_cases i <;> fin_cases j <;> first
      | exact (hne rfl).elim
      | exact ⟨0, rfl⟩
      | exact ⟨1, rfl⟩
  obtain ⟨l, hl⟩ := hc
  have hzero := side_weight_zero j t
  rw [← h, ← hl, StdSimplex.weights_map,
    Finsupp.mapDomain_apply_of_injective (sideCorner_injective i)] at hzero
  exact (ne_of_gt (hs l)) hzero

private theorem slot_of_open_slot (R : CellRealization K M) {p q : Fin f × Fin 3}
    {s t : EdgeDomain} (hs : (R.edgeParameter p.1 p.2).symm s ∈ positiveWeights)
    (h : slotPoint R p s = slotPoint R q t) : p = q := by
  apply Prod.ext (congrArg (fun z : FacePoints f => z.1) h)
  exact side_of_open_side hs (eq_of_heq (Sigma.mk.inj_iff.mp h).2)

/-- An open point of an unsewn slot has a singleton quotient fibre. -/
theorem unsewn_open_slot_unique (R : CellRealization K M)
    (p : Faces faces) (i : Fin 3) (t : EdgeDomain) (hlabel : M.faceEdge p.val i ∉ removed)
    (ht : (R.edgeParameter p.val i).symm t ∈ positiveWeights)
    (z : PartialPoints faces)
    (hz : Quot.mk (partialIdentification R faces removed) z = partialSide R removed p i t) :
    z = ⟨p, sideParameter R p.val i t⟩ := by
  let x : PartialPoints faces := ⟨p, sideParameter R p.val i t⟩
  let mark : PartialCut R faces removed → Prop := Quot.lift (fun y => y = x) (by
    intro y₀ y₁ h
    obtain ⟨r, s, u, hr, he, h₀, h₁⟩ := h
    apply propext
    constructor
    · rintro rfl
      have eq : (p.val, i) = r := slot_of_open_slot R ht h₀
      exfalso
      apply hlabel
      change M.faceEdge (p.val, i).1 (p.val, i).2 ∈ removed
      rwa [eq]
    · rintro rfl
      have eq : (p.val, i) = s := slot_of_open_slot R ht h₁
      exfalso
      apply hlabel
      change M.faceEdge (p.val, i).1 (p.val, i).2 ∈ removed
      rwa [eq, ← he])
  have h : mark (Quot.mk _ x) := rfl
  have hz' : mark (Quot.mk _ z) := hz.symm ▸ h
  exact hz'

theorem unsewn_open_slot_disjoint (R : CellRealization K M)
    (p q : Faces faces) (i j : Fin 3) (t u : EdgeDomain) (hlabel : M.faceEdge p.val i ∉ removed)
    (ht : (R.edgeParameter p.val i).symm t ∈ positiveWeights)
    (he : partialSide R removed p i t = partialSide R removed q j u) :
    (p.val, i) = (q.val, j) := by
  have h := unsewn_open_slot_unique R p i t hlabel ht ⟨q, sideParameter R q.val j u⟩ he.symm
  exact slot_of_open_slot R ht (congrArg forget h.symm)

end Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsUnsewnSlots
