/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.TorusTwoHoledCutIndexedMesh
import Bolza.PaperSkeleton.BersDraft.CutTopologySideArea
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.TorusSideHandleIndexedDefect

open Set MeasureTheory PaperSkeleton.Model PaperSkeleton.Geodesics
open PaperSkeleton.BersDraft.CutMeshIncidenceCounts
open PaperSkeleton.BersDraft.CutTopologySideArea (native_volume_ne_top)
open PaperSkeleton.BersDraft.CutTopologyTriangleProjection
open TorusTwoHoledCutIndexedCore TorusTwoHoledCutIndexedMesh
open scoped BigOperators

variable {X : Surface} {n : ℕ} {c : Fin n → SimpleGeodesic X} {A : Collars c}
variable {D : Core A} {k : Fin D.count}

private theorem sum_vertex_angles (T : RealizedPiece D k) :
    (∑ q, ∑ j, (T.patch q).angle j) =
      2 * Real.pi * (↑((Finset.univ \ boundaryVertices T.mesh).card) : ℝ) +
        Real.pi * (↑(boundaryVertices T.mesh).card : ℝ) := by
  let label (p : Fin T.f × Fin 3) := T.mesh.corner p.1 p.2
  let angle (p : Fin T.f × Fin 3) := (T.patch p.1).angle p.2
  have hsum : (∑ a : Fin T.v, ∑ p ∈ (Finset.univ : Finset (Fin T.f × Fin 3)).filter
        (fun p => label p = a), angle p) = ∑ p, angle p :=
    Finset.sum_fiberwise_of_maps_to (g := label) (fun p _ => Finset.mem_univ (label p)) angle
  rw [Fintype.sum_prod_type] at hsum
  calc
    _ = (∑ a : Fin T.v, ∑ p ∈ (Finset.univ : Finset (Fin T.f × Fin 3)).filter
        (fun p => label p = a), angle p) := hsum.symm
    _ = (∑ a, if a ∈ boundaryVertices T.mesh then Real.pi else 2 * Real.pi) :=
      Finset.sum_congr rfl (fun a _ => T.vertexAngle a)
    _ = _ := by
      rw [sum_boundary_weights, nsmul_eq_mul, nsmul_eq_mul]
      ring

private theorem area_eq_defect_sum (T : RealizedPiece D k) :
    (PaperSkeleton.Model.volume X).real (D.side k) = ∑ f, (Real.pi - ∑ j, (T.patch f).angle j) := by
  have hm := measure_congr T.cover
  have hsum := measure_iUnion₀ T.faceDisjoint
    (fun f => (T.patch f).measurable_face.nullMeasurableSet)
  rw [tsum_fintype] at hsum
  change (PaperSkeleton.Model.volume X (D.side k)).toReal = _
  rw [hm, hsum, ENNReal.toReal_sum (fun f _ => native_volume_ne_top X (T.patch f).face)]
  exact Finset.sum_congr rfl (fun f _ => (T.patch f).area_eq_defect)

/-- Triangle defects and the boundary and interior vertex stars give the
Euler count of this indexed realization. -/
theorem area_eq_neg_two_pi_mul_mesh_euler (T : RealizedPiece D k) :
    (PaperSkeleton.Model.volume X).real (D.side k) =
      -2 * Real.pi * (((T.v : ℤ) - T.e + T.f : ℤ) : ℝ) := by
  let vi := (Finset.univ \ boundaryVertices T.mesh).card
  let vb := (boundaryVertices T.mesh).card
  let ei := (Finset.univ \ T.mesh.boundaryEdges).card
  let eb := T.mesh.boundaryEdges.card
  have hvNat : T.v = vi + vb := by
    simpa only [Finset.card_univ, Fintype.card_fin, vi, vb] using
      (Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (boundaryVertices T.mesh))).symm
  have heNat : T.e = ei + eb := by
    simpa only [Finset.card_univ, Fintype.card_fin, ei, eb] using
      (Finset.card_sdiff_add_card_eq_card (Finset.subset_univ T.mesh.boundaryEdges)).symm
  have hv : (T.v : ℝ) = (vi : ℝ) + (vb : ℝ) := by exact_mod_cast hvNat
  have he : (T.e : ℝ) = (ei : ℝ) + (eb : ℝ) := by exact_mod_cast heNat
  have hi : 3 * (T.f : ℝ) = 2 * (ei : ℝ) + (eb : ℝ) := by
    exact_mod_cast face_slot_count T.mesh
  have hb : (eb : ℝ) = (vb : ℝ) := by
    exact_mod_cast (card_boundaryVertices_eq_card_boundaryEdges T.mesh).symm
  rw [area_eq_defect_sum T, Finset.sum_sub_distrib, sum_vertex_angles T]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Int.cast_sub, Int.cast_add, Int.cast_natCast, hv, he]
  linear_combination Real.pi * hi - Real.pi * hb

end Bolza.TorusSideHandleIndexedDefect
