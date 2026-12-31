/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.CutMeshPlanarNormalActualChamberRim
public import Bolza.CutMeshPlanarNormalChamberEndpointClasses
public import Bolza.CutMeshPlanarNormalChamberFrontier
public import Bolza.CutMeshPlanarNormalBoundaryEndCoordinates
import Bolza.CutMeshPlanarNormalRoundPartition
import Mathlib.Tactic.FinCases

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.CutMeshPlanarNormalWholeCuffChambers

open Set Metric Topology Convexity
open ThinPartFermi (Plane)
open PaperSkeleton.BersDraft.CutMeshBase PaperSkeleton.BersDraft.CutMeshCellRealization
open PaperSkeleton.BersDraft.CutMeshDualTree PaperSkeleton.BersDraft.CutMeshEqualityPantsForest
open PaperSkeleton.BersDraft.CutMeshEqualityPantsArcAttachment (Disk)
open PaperSkeleton.BersDraft.CutMeshEqualityPantsDisk
open CutMeshPlanarNormalRim CutMeshPlanarNormalBridgeRim CutMeshPlanarNormalEndpoint
open CutMeshPlanarNormalMarkedCircle CutMeshPlanarNormalForestWindows CutMeshPlanarNormalCircleChords
open CutMeshPlanarNormalBandWindowMatch CutMeshPlanarNormalChamberEndpointClasses
open CutMeshPlanarNormalActualChamberRim CutMeshPlanarNormalBoundaryEndCoordinates
open CutMeshPlanarNormalCuffVertexClasses CutMeshPlanarNormalDiskChambers CutMeshPlanarNormalChamberFrontier

variable {Y : Type} [TopologicalSpace Y] {v e f b : ℕ}
variable {K : CWComplex (univ : Set Y)} {M : SurfaceMesh v e f b} {removed : Finset (Fin e)}

/-- The image of every original slot of a labelled cuff in the angular disk. -/
def roundCuff (R : CellRealization K M) (E : TreeCut R removed ≃ₜ Disk)
    (hE : ∀ x : TreeCut R removed, (E x).val ∈ sphere (0 : Plane) 1 ↔ x ∈ retainedRim R removed)
    (i : Fin b) : Set ℂ :=
  {z | ∃ (j : Fin ((M.cycle i).length + 1)) (s : RetainedSlot M removed) (t : EdgeDomain),
    slotLabel s = (M.cycle i).edge j ∧ roundSlot R E hE s t = z}

private theorem vertex_of_round_cuff_slot (R : CellRealization K M)
    (i : Fin b) (j : Fin ((M.cycle i).length + 1)) {s : RetainedSlot M removed}
    (hs : slotLabel s = (M.cycle i).edge j) (k : Fin 2) :
    endVertex R (s, k) ∈ range (M.cycle i).vertex := by
  obtain ⟨h₀, h₁⟩ := endpoints_of_cuff_edge M (R.edgeEnds (slotLabel s)) hs.symm
  fin_cases k
  · exact h₀
  · exact h₁

/-- All slots of a cuff lie on the frontier of one chamber. Distinct
cuff labels have distinct chambers. This uses the whole labelled
cycle, including each of its original slot endpoints. -/
theorem whole_cuffs_in_distinct_chambers (R : CellRealization K M)
    (D : DualTree M Finset.univ removed) (hχ : (v : ℤ) - (e : ℤ) + (f : ℤ) + (b : ℤ) = 2)
    (E : TreeCut R removed ≃ₜ Disk)
    (hE : ∀ z : TreeCut R removed, (E z).val ∈ sphere (0 : Plane) 1 ↔ z ∈ retainedRim R removed)
    (p q : {a : Fin e // a ∈ forestEdges M removed} → RetainedSlot M removed)
    (hpq : ∀ i, p i ≠ q i ∧ slotLabel (p i) = i.val ∧ slotLabel (q i) = i.val)
    (r : {a : Fin e // a ∈ forestEdges M removed} → ℝ)
    (B : ∀ i, BandWindowMatch R E hE (p i) (q i) (r i)) :
    let J := {a : Fin e // a ∈ forestEdges M removed}
    let m := roundPoint ∘ circleMidpoint R E hE
    let P := m ∘ p
    let Q := m ∘ q
    let w := fun i => (B i).width
    ∃ L : Fin b ↪ (J → Bool), ∀ i, (roundCuff R E hE i).Nonempty ∧
      roundCuff R E hE i ⊆ strictChamber P Q w (L i) ∩ frontier (closure (strictChamber P Q w (L i))) := by
  classical
  let J := {a : Fin e // a ∈ forestEdges M removed}
  let m := roundPoint ∘ circleMidpoint R E hE
  let P := m ∘ p
  let Q := m ∘ q
  let w (i : J) := (B i).width
  let z (x : RimEnd M removed) := roundSlot R E hE x.1 (StdSimplex.single x.2)
  have hr (i : J) : 0 < w i := (B i).positive
  have hslot (i : Fin b) : ∃ s : RetainedSlot M removed, slotLabel s = (M.cycle i).edge 0 := by
    obtain ⟨s, hs, _⟩ := exists_unique_boundary_slot D
      ((M.boundaryCover ((M.cycle i).edge 0)).mpr ⟨i, 0, rfl⟩)
    exact ⟨s, hs⟩
  let base (i : Fin b) : RimEnd M removed := ⟨Classical.choose (hslot i), 0⟩
  have hbase (i : Fin b) : slotLabel (base i).1 = (M.cycle i).edge 0 := Classical.choose_spec (hslot i)
  have hv (i : Fin b) : endVertex R (base i) ∈ range (M.cycle i).vertex :=
    vertex_of_round_cuff_slot R i 0 (hbase i) 0
  let c (i : Fin b) := chamberSigns P Q (z (base i))
  have hclass (x y : RimEnd M removed) :
      chamberSigns P Q (z x) = chamberSigns P Q (z y) ↔
        CuffVertexClass M (endVertex R x) (endVertex R y) :=
    endpoint_signs_iff_cuff_vertex_class R D hχ E hE p q hpq x y
  have hc : Function.Injective c := by
    intro i j h
    by_contra hn
    exact vertices_on_distinct_cuffs_not_same_class M hn (hv i) (hv j) ((hclass _ _).mp h)
  refine ⟨⟨c, hc⟩, fun i => ⟨⟨z (base i), 0, (base i).1, StdSimplex.single 0, hbase i, rfl⟩, ?_⟩⟩
  rintro u ⟨j, s, t, hs, rfl⟩
  have hsb : slotLabel s ∈ M.boundaryEdges := (M.boundaryCover _).mpr ⟨i, j, hs.symm⟩
  obtain ⟨d, hd⟩ := cuff_slot_in_one_chamber R E hE p q r B
    (fun i => (hpq i).2.1.symm ▸ i.property) (fun i => (hpq i).2.2.symm ▸ i.property) s hsb
  have hsd : z (s, 0) ∈ strictChamber P Q w d := hd (mem_range_self _)
  have hd' : d = c i := (signs_of_mem_strictChamber P Q w hr hsd).symm.trans
    ((hclass (s, 0) (base i)).mpr (Or.inr ⟨i, vertex_of_round_cuff_slot R i j hs 0, hv i⟩))
  have hmem : roundSlot R E hE s t ∈ strictChamber P Q w (c i) := by
    have h := hd (mem_range_self t)
    rwa [hd'] at h
  have hne : (strictChamber P Q w (c i)).Nonempty := ⟨_, hmem⟩
  have hdist (i : J) : P i ≠ Q i := by
    intro h
    exact (hpq i).1 (CutMeshPlanarNormalRoundPartition.circle_midpoint_injective R E hE (roundPoint_injective h))
  refine ⟨hmem, ?_⟩
  change roundSlot R E hE s t ∈ frontier (closure (strictChamber P Q w (c i)))
  rw [closure_strictChamber_eq_weak P Q w (c i) hne, frontier_weakChamber P Q w (c i) hdist]
  refine ⟨⟨hmem.1, fun j => ?_⟩, Or.inl (roundSlot_mem_sphere R E hE s t)⟩
  have hbound : w j < signedSide (P j) (Q j) (c i j) (roundSlot R E hE s t) := hmem.2 j
  exact hbound.le

end Bolza.CutMeshPlanarNormalWholeCuffChambers
