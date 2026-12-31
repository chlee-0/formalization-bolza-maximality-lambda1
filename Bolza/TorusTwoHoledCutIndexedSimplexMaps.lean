/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.TorusTwoHoledCutIndexedSimplexData
public import Bolza.PaperSkeleton.BersDraft.CutMeshExistCharacteristic
import Bolza.PaperSkeleton.BersDraft.CutMeshExistSimplexInterval
import Bolza.PaperSkeleton.BersDraft.CutMeshExistSimplexDisk

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.TorusTwoHoledCutIndexedSimplexMaps

open Set Metric Topology
open PaperSkeleton.BersDraft.CutMeshBase PaperSkeleton.BersDraft.CutMeshCellRealization
open PaperSkeleton.BersDraft.CutMeshExistCharacteristic
open PaperSkeleton.BersDraft.CutMeshExistSimplexInterval
open PaperSkeleton.BersDraft.CutMeshExistSimplexDisk
open TorusTwoHoledCutIndexedSimplexData

variable {Y : Type} [TopologicalSpace Y] [T2Space Y]
variable {v e f b : ℕ} {M : SurfaceMesh v e f b}

def edgeCharacteristic (F : SimplexData (Y := Y) M) (a : Fin e) :
    Characteristic 1 (F.edgeMap a '' positiveWeights) (range (F.edgeMap a))
      (F.edgeMap a '' positiveWeightsᶜ) :=
  Classical.choice (by
    obtain ⟨E, hE⟩ := exists_simplexInterval
    exact exists_characteristic E positiveWeights hE (F.edgeMap a) (F.edgeMap a).continuous
      (F.edgeFibre a))

def faceCharacteristic (F : SimplexData (Y := Y) M) (q : Fin f) :
    Characteristic 2 (F.faceMap q '' positiveWeights) (range (F.faceMap q))
      (F.faceMap q '' positiveWeightsᶜ) :=
  Classical.choice (by
    obtain ⟨E, hE⟩ := exists_simplexDisk
    exact exists_characteristic E positiveWeights hE (F.faceMap q) (F.faceMap q).continuous
      (F.faceFibre q))

def cellMap (F : SimplexData (Y := Y) M) :
    (d : ℕ) → CellIndex v e f d → PartialEquiv (Fin d → ℝ) Y
  | 0, a => PartialEquiv.single 0 (F.vertexPoint a)
  | 1, a => (edgeCharacteristic F a).map
  | 2, q => (faceCharacteristic F q).map
  | _ + 3, i => nomatch i

theorem cell_source (F : SimplexData (Y := Y) M) (d : ℕ) (i : CellIndex v e f d) :
    (cellMap F d i).source = ball 0 1 := by
  rcases d with _ | _ | _ | d
  · ext u
    have hu : u = 0 := Subsingleton.elim _ _
    subst u
    simp [cellMap]
  · exact (edgeCharacteristic F i).source
  · exact (faceCharacteristic F i).source
  · exact i.elim

theorem cell_continuous (F : SimplexData (Y := Y) M) (d : ℕ) (i : CellIndex v e f d) :
    ContinuousOn (cellMap F d i) (closedBall 0 1) := by
  rcases d with _ | _ | _ | d
  · exact continuousOn_const
  · exact (edgeCharacteristic F i).continuous_closed
  · exact (faceCharacteristic F i).continuous_closed
  · exact i.elim

theorem cell_inverse_continuous (F : SimplexData (Y := Y) M) (d : ℕ) (i : CellIndex v e f d) :
    ContinuousOn (cellMap F d i).symm (cellMap F d i).target := by
  rcases d with _ | _ | _ | d
  · exact continuousOn_const
  · exact (edgeCharacteristic F i).continuous_inverse
  · exact (faceCharacteristic F i).continuous_inverse
  · exact i.elim

theorem cell_open_image (F : SimplexData (Y := Y) M) (d : ℕ) (i : CellIndex v e f d) :
    cellMap F d i '' ball 0 1 = openImage F.vertexPoint F.edgeMap F.faceMap d i := by
  rcases d with _ | _ | _ | d
  · rw [← cell_source F 0 i, (cellMap F 0 i).image_source_eq_target]
    rfl
  · exact (edgeCharacteristic F i).open_image
  · exact (faceCharacteristic F i).open_image
  · exact i.elim

end Bolza.TorusTwoHoledCutIndexedSimplexMaps
