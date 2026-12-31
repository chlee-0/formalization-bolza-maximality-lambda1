/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.TorusTwoHoledCutIndexedMesh
public import Bolza.TorusTwoHoledCutCappedParity
public import Bolza.TorusTwoHoledCutMeshEuler
import Bolza.TorusTwoHoledCutMeshDefect
import Bolza.TorusTwoHoledCutEuler
import Mathlib.Tactic.FinCases

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.TorusTwoHoledCutIndexedDouble

open Set Topology
open PaperSkeleton.Model PaperSkeleton.Geodesics
open PaperSkeleton.BersDraft.CutTopologyCoreEuler (eulerCount)
open TorusTwoHoledGeomMinimum TorusTwoHoledCutMeshCore TorusTwoHoledCutMeshEuler
open TorusTwoHoledCutIndexedCore TorusTwoHoledCutIndexedMesh TorusTwoHoledCutCappedParity

variable {S : GenusTwo} {c₀ α : SimpleGeodesic S.val}

private def pair (c₀ α : SimpleGeodesic S.val) : Fin 2 → SimpleGeodesic S.val :=
  ![c₀, α]

private theorem pair_trace (i : Fin 2) :
    range ((pair c₀ α) i).path = TorusTwoHoledCutPieces.trace c₀ α i := by
  fin_cases i <;> rfl

private theorem pair_disjoint (hd : α ∈ alphaFamily c₀) :
    Pairwise (fun i j => Disjoint (range ((pair c₀ α) i).path) (range ((pair c₀ α) j).path)) := by
  have h : Disjoint (range α.path) (range c₀.path) := hd
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact (hij rfl).elim
  · exact h.symm
  · exact h
  · exact (hij rfl).elim

private theorem pair_union :
    (⋃ i, range ((pair c₀ α) i).path) = range c₀.path ∪ range α.path := by
  ext x
  constructor
  · intro hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    fin_cases i
    · exact Or.inl hi
    · exact Or.inr hi
  · rintro (hx | hx)
    · exact mem_iUnion.mpr ⟨0, hx⟩
    · exact mem_iUnion.mpr ⟨1, hx⟩

private def pairCollars (A : Collars (pair c₀ α)) : TorusTwoHoledCutPieces.TwoCollars c₀ α :=
  ⟨A.tube, A.chart, A.openTube, A.disjointTube, fun i => (A.centerTrace i).trans (pair_trace i)⟩

private def pairPieces {A : Collars (pair c₀ α)} (D : Core A) : Pieces c₀ α where
  collars := pairCollars A
  count := D.count
  piece := D.piece
  side := D.side
  incident := D.incident
  compactCover := D.compactCover
  pieceDisjoint := D.pieceDisjoint
  pieceCompact := D.pieceCompact
  pieceConnected := D.pieceConnected
  sideOpen := D.sideOpen
  sideConnected := D.sideConnected
  sideDisjoint := D.sideDisjoint
  cover := by simpa only [pair_union] using D.cover
  compress := D.compress
  pieceBoundary := D.pieceBoundary
  sideFrontier := fun k => by
    rw [D.sideFrontier k]
    simp only [pair_trace]

private def pairMesh {A : Collars (pair c₀ α)} {D : Core A} {k : Fin D.count}
    (T : RealizedPiece D k) : PieceMesh (pairPieces D) k where
  cw := T.cw
  finiteCells := T.finiteCells
  dimension := T.dimension
  v := T.v
  e := T.e
  f := T.f
  mesh := T.mesh
  cells := T.cells
  cuffLabel := T.cuffLabel
  cuffTrace := T.cuffTrace
  patch := T.patch
  patchTrace := T.patchTrace
  faceDisjoint := T.faceDisjoint
  cover := T.cover
  vertexAngle := T.vertexAngle

/-- The rotation input is the orientation and vertex-link count on
the realized mesh of a cut with the given cuff count. -/
def CutRotationData (n : ℕ) : Prop :=
  ∀ {S : GenusTwo} {c : Fin n → SimpleGeodesic S.val} {A : Collars c}
    {D : Core A} {k : Fin D.count} (T : RealizedPiece D k),
    Nonempty (CappedRotation T.mesh)

/-- Specializing the shared indexed cut to the actual pair preserves
each bank, the CW realization, and the triangle labels. -/
theorem twoCutMeshData_of_upstream (hmesh : RealizedCutData 2)
    (hrotation : CutRotationData 2) : TwoCutMeshData := by
  intro S c₀ α hd
  obtain ⟨A, D, hD⟩ := hmesh S (pair c₀ α) (pair_disjoint hd)
  refine ⟨pairPieces D, ?_⟩
  intro k
  obtain ⟨T⟩ := hD k
  obtain ⟨R⟩ := hrotation T
  refine ⟨pairMesh T, ?_⟩
  rw [TorusTwoHoledCutMeshDefect.euler_eq_mesh_counts (pairMesh T)]
  exact cappedEuler_even R

/-- Apply the checked Euler and one-bank separation argument to the
two-cuff specialization of the shared mesh. -/
theorem doubleCutConnected_of_upstream (hmesh : RealizedCutData 2)
    (hrotation : CutRotationData 2) : DoubleCutConnected :=
  TorusTwoHoledCutEuler.doubleCutConnected_of_upstream
    (twoCutEulerData_of_mesh (twoCutMeshData_of_upstream hmesh hrotation))

end Bolza.TorusTwoHoledCutIndexedDouble
