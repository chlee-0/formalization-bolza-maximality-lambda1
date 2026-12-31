/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.TorusTwoHoledGeomAffineFanOrientation
public import Bolza.TorusTwoHoledCutIndexedCollars
import all Bolza.TorusTwoHoledCutIndexedDouble
import Bolza.TorusTwoHoledCutMeshDefect
import Bolza.TorusTwoHoledCutEuler

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.TorusTwoHoledGeomAffineDoubleCut

open Set PaperSkeleton.Model PaperSkeleton.Geodesics
open TorusTwoHoledGeomMinimum TorusTwoHoledGeomAffineFanOrientation
open TorusTwoHoledCutIndexedCore TorusTwoHoledCutIndexedCollars TorusTwoHoledCutIndexedMesh
open TorusTwoHoledCutIndexedDouble TorusTwoHoledCutCappedParity
open TorusTwoHoledCutFaceTracedFan TorusTwoHoledCutMeshEuler
open TorusSideHandleFanCorners

/-- The indexed mesh supplier retains the native affine formula on its
chosen faces. The face orientation can then be constructed on those faces. -/
def AffineFansInCollars (n : ℕ) [NeZero n] : Prop :=
  ∀ (S : GenusTwo) (c : Fin n → SimpleGeodesic S.val)
    (hd : Pairwise (fun i j => Disjoint (range (c i).path) (range (c j).path))),
    let A := (exists_collars c hd).some
    ∃ D : Core A, ∀ k, ∃ B : FaceTracedFan D k, AffineFanCompression B

/-- Forgetting the affine formula gives the existing indexed mesh supplier. -/
theorem realizedCutData_of_affine_fans {n : ℕ} [NeZero n] (h : AffineFansInCollars n) :
    RealizedCutData n := by
  intro S c hd
  obtain ⟨D, hD⟩ := h S c hd
  refine ⟨(exists_collars c hd).some, D, fun k => ?_⟩
  obtain ⟨B, _⟩ := hD k
  exact ⟨realizeFan B⟩

/-- Retain the selected affine fans through the passage from the indexed
cut to the two-cuff mesh and derive capped parity on each piece. -/
theorem twoCutMeshData_of_affine_fans (h : AffineFansInCollars 2) : TwoCutMeshData := by
  intro S c₀ α hd
  obtain ⟨D, hD⟩ := h S (pair c₀ α) (pair_disjoint hd)
  refine ⟨pairPieces D, ?_⟩
  intro k
  obtain ⟨B, hB⟩ := hD k
  obtain ⟨R⟩ := capped_rotation_of_affine_fan B hB
  refine ⟨pairMesh (realizeFan B), ?_⟩
  rw [TorusTwoHoledCutMeshDefect.euler_eq_mesh_counts (pairMesh (realizeFan B))]
  exact cappedEuler_even R

/-- The affine mesh supplier is the sole input to the double-cut atom. -/
theorem doubleCutConnected_of_affine_fans (h : AffineFansInCollars 2) : DoubleCutConnected :=
  TorusTwoHoledCutEuler.doubleCutConnected_of_upstream
    (twoCutEulerData_of_mesh (twoCutMeshData_of_affine_fans h))

end Bolza.TorusTwoHoledGeomAffineDoubleCut
