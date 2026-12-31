/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsRimGerms
public import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsTreeMarks
public import Bolza.CutMeshPlanarNormalEndpoint
public import Bolza.CutMeshPlanarNormalBridgeRim
import Mathlib.Tactic.FinCases

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsEndpointIncidence

open Set Metric Topology Function Convexity
open ThinPartFermi (Plane)
open CutMeshBase CutMeshCellRealization CutMeshDualTree
open CutMeshEqualityPantsDisk CutMeshEqualityPantsTreeDisk CutMeshEqualityPantsTreeMarks
open CutMeshEqualityPantsRimGerms CutMeshEqualityPantsEdgeInterval
open CutMeshPlanarNormalRim CutMeshPlanarNormalEndpoint CutMeshPlanarNormalBridgeRim

variable {Y : Type} [TopologicalSpace Y] {v e f b : ℕ}
variable {K : CWComplex (univ : Set Y)} {M : SurfaceMesh v e f b} {removed : Finset (Fin e)}

/-- Discharge the marked disk premise of the forest sewing using the
checked dual-tree induction on the same realized mesh. -/
theorem marked_disk (R : CellRealization K M) (D : DualTree M Finset.univ removed) :
    MarkedDisk R removed :=
  exists_treeCut_disk R D

private theorem same_slot_same_endpoint (R : CellRealization K M)
    (D : DualTree M Finset.univ removed) {x y : RimEnd M removed}
    (hp : x.1 = y.1) (he : endPoint R x = endPoint R y) : x = y := by
  apply Prod.ext hp
  apply StdSimplex.single_injective (R := ℝ)
  have hside : cutSide R removed x.1.val (StdSimplex.single x.2) =
      cutSide R removed x.1.val (StdSimplex.single y.2) := by
    change cutSide R removed x.1.val (StdSimplex.single x.2) =
      cutSide R removed y.1.val (StdSimplex.single y.2) at he
    rw [← hp] at he
    exact he
  exact (cutSide_closedEmbedding R D x.1.val).injective hside

/-- Each cut boundary vertex has exactly two surviving slot ends. The
other end is unique in the actual tree-cut quotient even when several
corner occurrences have the same label in the fully sewn piece. -/
theorem exists_unique_cut_endpoint_mate (R : CellRealization K M)
    (D : DualTree M Finset.univ removed) (x : RimEnd M removed) :
    ∃! y : RimEnd M removed, y ≠ x ∧ endPoint R y = endPoint R x := by
  obtain ⟨E, hE⟩ := exists_treeCut_disk R D
  let m (l : RetainedSlot M removed) : unitInterval → TreeCut R removed :=
    cutSide R removed l.val ∘ edgeInterval.symm
  have hc (l : RetainedSlot M removed) : Continuous (m l) :=
    (cutSide_continuous R removed l.val).comp edgeInterval.symm.continuous
  have hi (l : RetainedSlot M removed) : Injective (m l) :=
    (cutSide_closedEmbedding R D l.val).injective.comp edgeInterval.symm.injective
  have hR (l : RetainedSlot M removed) (t : unitInterval) :
      (E (m l t)).val ∈ sphere (0 : Plane) 1 :=
    (hE _).mpr ⟨l.val, l.property, edgeInterval.symm t, rfl⟩
  have hcvr (z : TreeCut R removed) (hz : (E z).val ∈ sphere (0 : Plane) 1) :
      ∃ l : RetainedSlot M removed, ∃ t, m l t = z := by
    obtain ⟨p, hp, t, ht⟩ := (hE z).mp hz
    exact ⟨⟨p, hp⟩, edgeInterval t, by simpa only [m, comp_apply, edgeInterval.symm_apply_apply] using ht⟩
  have hd (k l : RetainedSlot M removed) (hne : l ≠ k)
      (s t : unitInterval) (h₀ : t ≠ 0) (h₁ : t ≠ 1) : m l s ≠ m k t := by
    intro h
    have he := cutSide_open_disjoint R (p := k.val) (q := l.val) k.property h₀ h₁
      (edgeInterval.symm s) h.symm
    exact hne (Subtype.ext he.symm)
  have hme (l : RetainedSlot M removed) (i : Fin 2) :
      m l (edgeInterval (StdSimplex.single i)) = endPoint R (l, i) := by
    change cutSide R removed l.val (edgeInterval.symm (edgeInterval (StdSimplex.single i))) = _
    rw [edgeInterval.symm_apply_apply] <;> rfl
  have hme₀ (l : RetainedSlot M removed) : m l 0 = endPoint R (l, (0 : Fin 2)) := by
    simpa only [edgeInterval_single_zero] using hme l 0
  have hme₁ (l : RetainedSlot M removed) : m l 1 = endPoint R (l, (1 : Fin 2)) := by
    simpa only [edgeInterval_single_one] using hme l 1
  let w := edgeInterval (StdSimplex.single x.2)
  have h_end (i : Fin 2) :
      edgeInterval (StdSimplex.single i) = 0 ∨ edgeInterval (StdSimplex.single i) = 1 := by
    fin_cases i
    · exact Or.inl edgeInterval_single_zero
    · exact Or.inr edgeInterval_single_one
  obtain ⟨l, ⟨hne, hm⟩, hu⟩ :=
    exists_unique_rim_neighbor E m hc hi hR hcvr hd x.1 w (h_end x.2)
  have hl : ∃ i : Fin 2, endPoint R (l, i) = endPoint R x := by
    rcases hm with h | h
    · exact ⟨0, (hme₀ l).symm.trans (h.trans (hme x.1 x.2))⟩
    · exact ⟨1, (hme₁ l).symm.trans (h.trans (hme x.1 x.2))⟩
  obtain ⟨i, hei⟩ := hl
  refine ⟨(l, i), ⟨fun he => hne (congrArg (fun z : RimEnd M removed => z.1) he), hei⟩, ?_⟩
  rintro y ⟨hy, hyt⟩
  have hyne : y.1 ≠ x.1 := fun he => hy (same_slot_same_endpoint R D he hyt)
  have hmy : m y.1 (edgeInterval (StdSimplex.single y.2)) = m x.1 w :=
    (hme y.1 y.2).trans (hyt.trans (hme x.1 x.2).symm)
  have hly : y.1 = l := hu _ ⟨hyne, by
    rcases h_end y.2 with he | he
    · exact Or.inl ((congrArg (m y.1) he).symm.trans hmy)
    · exact Or.inr ((congrArg (m y.1) he).symm.trans hmy)⟩
  exact same_slot_same_endpoint R D hly (hyt.trans hei.symm)

theorem cut_endpoints_meet_only_on_distinct_slots (R : CellRealization K M)
    (D : DualTree M Finset.univ removed) {x y : RimEnd M removed}
    (he : endPoint R x = endPoint R y) (hne : x ≠ y) : x.1 ≠ y.1 :=
  fun hp => hne (same_slot_same_endpoint R D hp he)

end Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsEndpointIncidence
