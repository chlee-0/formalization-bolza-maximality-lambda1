/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.TorusTwoHoledCutActualBankCycles
public import Bolza.TorusTwoHoledCutNumberedInteriorCount
public import Bolza.TorusTwoHoledGeomNumberedAffineFan

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.TorusTwoHoledCutCanonicalBankCycles

open Set Topology PaperSkeleton.Model PaperSkeleton.Geodesics
open PaperSkeleton.BersDraft.CutMeshCellRealization PaperSkeleton.BersDraft.CutMeshBase
open TorusTwoHoledCutIndexedCore TorusTwoHoledCutCompatibleCore TorusTwoHoledCutMarkedClipping
open TorusTwoHoledCutLabelledFan TorusTwoHoledCutCoherentFaces
open TorusTwoHoledCutActualBankCycles TorusTwoHoledCutBankCycles TorusTwoHoledCutNumberedAttaching
open TorusTwoHoledCutAngularBankPartition TorusTwoHoledCutBankCoordinates
open TorusTwoHoledCutNumberedLeafReadout TorusTwoHoledCutNumberedInteriorCount
open TorusSideHandleClosedLabels TorusSideHandleClosedIncidence
open scoped UpperHalfPlane

variable {Y : Type} [TopologicalSpace Y] {m : ℕ}

/-- Use the leaf labels of the existing affine-mesh constructor. -/
def canonicalNumbering (G : Fin m → C(FaceDomain, Y)) : TorusTwoHoledCutSimplexLabels.Numbering G where
  v := Nat.card (VertexLabel G)
  e := Nat.card (EdgeLabel G)
  vertex := vertexNumber G
  edge := edgeNumber G

variable {X : Surface} {n : ℕ} {c : Fin n → SimpleGeodesic X} {A : Collars c}
variable {o : ℍ} {P : MarkedClipping c o} {d : ℕ} {C : CompatibleCore A}
variable {L : ClosedFaces C P d} {k : Fin C.core.count}
variable (E : Fin m ≃ SideFace L k)

private theorem edge_meets_bank_iff (q : Fin n × Bool)
    (a : Fin (Nat.card (EdgeLabel (numberedFaceMap E)))) :
    (bankEdge (canonicalNumbering (numberedFaceMap E)) q a).Nonempty ↔
      ∃ t ∈ positiveWeights, (edgeMap (numberedFaceMap E) a t).val ∈ bank A q := by
  constructor
  · rintro ⟨θ, _, ⟨t, ht, rfl⟩, hθ⟩
    exact ⟨t, ht, θ, hθ.symm⟩
  · rintro ⟨t, ht, θ, hθ⟩
    exact ⟨θ, edgeMap (numberedFaceMap E) a t, ⟨t, ht, rfl⟩, hθ.symm⟩

/-- The cycles live on the canonical edge and vertex labels and
cover exactly the edges meeting their signed bank at an open point. -/
theorem exists_canonical_bank_cycles (H : Coherence L)
    (hvertex : ∀ p r, cornerPoint (numberedFaceMap E) p ∉ openSlot (numberedFaceMap E) r)
    (hss : ∀ p r, (openSlot (numberedFaceMap E) p ∩ openSlot (numberedFaceMap E) r).Nonempty →
      openSlot (numberedFaceMap E) p = openSlot (numberedFaceMap E) r) :
    ∃ (cuffLabel : Fin (boundaryCount C.core.incident k) ≃
          {q : Fin n × Bool // C.core.incident q = k})
      (cycle : Fin (boundaryCount C.core.incident k) → BoundaryCycle (ends (numberedFaceMap E))),
      (Pairwise fun i j => Disjoint (range (cycle i).vertex) (range (cycle j).vertex)) ∧
      (Pairwise fun i j => Disjoint (range (cycle i).edge) (range (cycle j).edge)) ∧
      (∀ i, (⋃ j, range (fun t : EdgeDomain =>
        (edgeMap (numberedFaceMap E) ((cycle i).edge j) t).val)) = bank A (cuffLabel i).val) ∧
      ∀ i a, a ∈ range (cycle i).edge ↔
        ∃ t ∈ positiveWeights, (edgeMap (numberedFaceMap E) a t).val ∈ bank A (cuffLabel i).val := by
  classical
  let N := canonicalNumbering (numberedFaceMap E)
  obtain ⟨T⟩ := exists_attaching N (fun j => sideMap_injective (E j))
  let Q := {q : Fin n × Bool // C.core.incident q = k}
  let label : Fin (boundaryCount C.core.incident k) ≃ Q := (Finite.equivFin Q).symm
  have hGaps (i : Fin (boundaryCount C.core.incident k)) :
      ∃ B : BankGaps N (label i).val, range B.edge = {a | (bankEdge N (label i).val a).Nonempty} :=
    exists_actual_bank_gaps H E N (label i).val (label i).property hvertex hss
  choose B hB using hGaps
  let cycle (i : Fin (boundaryCount C.core.incident k)) : BoundaryCycle (ends (numberedFaceMap E)) :=
    cycleOfBankGaps N T (B i)
  have hlabel {i j : Fin (boundaryCount C.core.incident k)} (hij : i ≠ j) :
      (label i).val ≠ (label j).val := fun h => hij (label.injective (Subtype.ext h))
  have htrace (i : Fin (boundaryCount C.core.incident k)) :
      (⋃ j, range (fun t : EdgeDomain =>
        (edgeMap (numberedFaceMap E) ((cycle i).edge j) t).val)) = bank A (label i).val :=
    cycle_bank_trace N T (B i)
  refine ⟨label, cycle, ?_, ?_, htrace, ?_⟩
  · intro i j hij
    apply disjoint_left.mpr
    rintro a ⟨p, hp⟩ ⟨r, hr⟩
    have hb (i : Fin (boundaryCount C.core.incident k)) (p : Fin ((cycle i).length + 1)) :
        (vertexPoint (numberedFaceMap E) ((cycle i).vertex p)).val ∈ bank A (label i).val :=
      ⟨_, ((B i).vertexPoint_eq p).symm⟩
    have hi := hb i p
    have hj := hb j r
    rw [hp] at hi
    rw [hr] at hj
    exact disjoint_left.mp (banks_disjoint A (hlabel hij)) hi hj
  · intro i j hij
    apply disjoint_left.mpr
    rintro a ⟨p, hp⟩ ⟨r, hr⟩
    let t : EdgeDomain := Convexity.StdSimplex.single 0
    have hb (i : Fin (boundaryCount C.core.incident k)) (p : Fin ((cycle i).length + 1)) :
        (edgeMap (numberedFaceMap E) ((cycle i).edge p) t).val ∈ bank A (label i).val :=
      (htrace i).le (mem_iUnion.mpr ⟨p, t, rfl⟩)
    have hi := hb i p
    have hj := hb j r
    rw [hp] at hi
    rw [hr] at hj
    exact disjoint_left.mp (banks_disjoint A (hlabel hij)) hi hj
  · intro i a
    change a ∈ range (B i).edge ↔ _
    rw [hB i]
    exact edge_meets_bank_iff E (label i).val a

end Bolza.TorusTwoHoledCutCanonicalBankCycles
