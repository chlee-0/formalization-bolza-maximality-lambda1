/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.TorusTwoHoledCutIndexedSimplexAttach
import Mathlib.Topology.CWComplex.Classical.Finite

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.TorusTwoHoledCutIndexedSimplexCW

open Set Metric Topology Filter
open PaperSkeleton.BersDraft.CutMeshBase PaperSkeleton.BersDraft.CutMeshCellRealization
open TorusTwoHoledCutIndexedSimplexData TorusTwoHoledCutIndexedSimplexMaps
open TorusTwoHoledCutIndexedSimplexAttach

variable {Y : Type} [TopologicalSpace Y] [T2Space Y]
variable {v e f b : ℕ} {M : SurfaceMesh v e f b}

private theorem index_finite (d : ℕ) : Finite (CellIndex v e f d) := by
  rcases d with _ | _ | _ | d
  · exact inferInstanceAs (Finite (Fin v))
  · exact inferInstanceAs (Finite (Fin e))
  · exact inferInstanceAs (Finite (Fin f))
  · exact inferInstanceAs (Finite Empty)

private theorem index_eventually_empty : ∀ᶠ d in atTop, IsEmpty (CellIndex v e f d) := by
  filter_upwards [eventually_ge_atTop 3] with d hd
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hd
  rw [Nat.add_comm 3 m]
  exact inferInstanceAs (IsEmpty Empty)

private theorem cell_pairwise (F : SimplexData (Y := Y) M) :
    (univ : Set (Σ d, CellIndex v e f d)).PairwiseDisjoint
      (fun di => cellMap F di.1 di.2 '' ball 0 1) := by
  intro i hi j hj hne
  change Disjoint (cellMap F i.1 i.2 '' ball 0 1) (cellMap F j.1 j.2 '' ball 0 1)
  rw [cell_open_image, cell_open_image]
  exact F.disjointOpen hi hj hne

/-- Realize the supplied simplex maps as a finite CW structure on their
actual target, using the characteristic maps from the cut-mesh proof. -/
@[no_expose] def complex (F : SimplexData (Y := Y) M) : CWComplex (univ : Set Y) :=
  CWComplex.mkFinite univ (CellIndex v e f) (cellMap F)
    index_eventually_empty index_finite (cell_source F) (cell_continuous F)
    (cell_inverse_continuous F) (cell_pairwise F) (cell_boundary F) (cell_cover F)

theorem complex_cell (F : SimplexData (Y := Y) M) (d : ℕ) :
    (complex F).cell d = CellIndex v e f d := by
  rfl

theorem complex_finite (F : SimplexData (Y := Y) M) (d : ℕ) :
    Finite ((complex F).cell d) := by
  rw [complex_cell]
  exact index_finite d

theorem complex_dim (F : SimplexData (Y := Y) M) (d : ℕ) :
    IsEmpty ((complex F).cell (d + 3)) := by
  rw [complex_cell]
  exact inferInstanceAs (IsEmpty Empty)

def cellEquiv (F : SimplexData (Y := Y) M) (d : ℕ) :
    CellIndex v e f d ≃ (complex F).cell d :=
  Equiv.cast (complex_cell F d).symm

theorem complex_map (F : SimplexData (Y := Y) M) (d : ℕ) (i : CellIndex v e f d) :
    (complex F).map d (cellEquiv F d i) = cellMap F d i := by
  rfl

theorem complex_open_image (F : SimplexData (Y := Y) M) (d : ℕ) (i : CellIndex v e f d) :
    (complex F).map d (cellEquiv F d i) '' ball 0 1 =
      openImage F.vertexPoint F.edgeMap F.faceMap d i := by
  rw [complex_map, cell_open_image]

/-- The construction keeps the original vertex, edge and face maps and
their attaching parameters in the same finite mesh. -/
def realization (F : SimplexData (Y := Y) M) : CellRealization (complex F) M where
  vertexCell := cellEquiv F 0
  edgeCell := cellEquiv F 1
  faceCell := cellEquiv F 2
  vertexPoint := F.vertexPoint
  edgeMap := F.edgeMap
  faceMap := F.faceMap
  edgeCorner := F.edgeCorner
  edgeEnds := F.edgeEnds
  edgeVertex := F.edgeVertex
  faceVertex := F.faceVertex
  edgeParameter := F.edgeParameter
  faceSide := F.faceSide
  vertexOpenCell := fun a => (complex_open_image F 0 a).symm
  edgeOpenCell := fun a => (complex_open_image F 1 a).symm
  faceOpenCell := fun q => (complex_open_image F 2 q).symm
  edgeInjOn := fun a _ hu _ _ h => F.edgeFibre a _ hu _ h
  faceInjOn := fun q _ hu _ _ h => F.faceFibre q _ hu _ h

end Bolza.TorusTwoHoledCutIndexedSimplexCW
