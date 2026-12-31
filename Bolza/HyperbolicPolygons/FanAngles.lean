/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.HyperbolicPolygons.FanCoverage
public import Bolza.HyperbolicPolygons.FanAngleCoordinates

@[expose] public section
noncomputable section

namespace Bolza.HyperbolicPolygons.FanAngles
open scoped UpperHalfPlane BigOperators
open Hexagon Area FanCoordinates FanCoverage FanAngleCoordinates
open ThinPartTriangleDirections (corner determinant_vertices determinant_cyclic)
open ThinPartTriangleAngles (corner_comm)
open ThinPartTriangleSquare (determinant)

theorem apex_corner_eq_increase (H : RightAngledHexagon) (i : Fin 4) :
    corner (H.vertex 0) (H.vertex (fanIndex i)) (H.vertex (fanIndex i + 1)) =
      corner (H.vertex 0) (H.vertex 1) (H.vertex (fanIndex i + 1)) -
      corner (H.vertex 0) (H.vertex 1) (H.vertex (fanIndex i)) := by
  have h₁ : H.vertex 0 ≠ H.vertex 1 := by
    intro h
    exact (show (0 : Fin 6) ≠ 1 by decide +kernel) (H.injective_vertex h)
  have hd := determinant_vertices _ _ _ (fan_determinant_ne H i)
  exact corner_eq_increase h₁ hd.1 hd.2.1
    (first_ray_nonneg H (vertex_in_region H (fanIndex i)))
    (first_ray_nonneg H (vertex_in_region H (fanIndex i + 1)))
    (orientation_fan H i)

/-- The four angles at the apex telescope along the ordered radial spokes. -/
theorem apex_angles_partition (H : RightAngledHexagon) :
    corner (H.vertex 0) (H.vertex 1) (H.vertex 2) +
      corner (H.vertex 0) (H.vertex 2) (H.vertex 3) +
      corner (H.vertex 0) (H.vertex 3) (H.vertex 4) +
      corner (H.vertex 0) (H.vertex 4) (H.vertex 5) =
      corner (H.vertex 0) (H.vertex 1) (H.vertex 5) := by
  let v := H.vertex
  have h₂ : corner (v 0) (v 2) (v 3) =
      corner (v 0) (v 1) (v 3) - corner (v 0) (v 1) (v 2) := apex_corner_eq_increase H 1
  have h₃ : corner (v 0) (v 3) (v 4) =
      corner (v 0) (v 1) (v 4) - corner (v 0) (v 1) (v 3) := apex_corner_eq_increase H 2
  have h₄ : corner (v 0) (v 4) (v 5) =
      corner (v 0) (v 1) (v 5) - corner (v 0) (v 1) (v 4) := apex_corner_eq_increase H 3
  change corner (v 0) (v 1) (v 2) + corner (v 0) (v 2) (v 3) +
    corner (v 0) (v 3) (v 4) + corner (v 0) (v 4) (v 5) = corner (v 0) (v 1) (v 5)
  linarith only [h₂, h₃, h₄]

/-- At a vertex that is neither the apex nor adjacent to it, the radial
diagonal splits the native corner into the two fan angles. -/
theorem internal_corner_partition (H : RightAngledHexagon) (i : Fin 6)
    (h₀ : 0 ≠ i) (h₁ : 0 ≠ i + 1) (h₂ : 0 ≠ i + 1 + 1) :
    corner (H.vertex (i+1)) (H.vertex (i+1+1)) (H.vertex 0) +
      corner (H.vertex (i+1)) (H.vertex 0) (H.vertex i) =
      corner (H.vertex (i+1)) (H.vertex i) (H.vertex (i+1+1)) := by
  let p := H.vertex i
  let x := H.vertex (i+1)
  let a := H.vertex (i+1+1)
  let t := H.vertex 0
  let e := orientation H
  have hpa : 0 < e * determinant p x a := orientation_consecutive H i
  have hbase : 0 < e * determinant x a p := by
    rw [determinant_cyclic p x a]
    exact hpa
  have hleft : 0 < e * determinant x a t := by
    apply oriented_det_pos (H.line (i+1)) e (H.start_mem (i+1)) (H.end_mem (i+1)) _ _ hbase
    · have hi₁ : i ≠ i+1 := by
        intro hh
        have hn : (0 : Fin 6) ≠ 1 := by decide +kernel
        exact hn (add_left_cancel ((add_zero i).trans hh))
      have hi₂ : i ≠ i+1+1 := by
        intro hh
        have hn : (0 : Fin 6) ≠ 1+1 := by decide +kernel
        exact hn (add_left_cancel ((add_zero i).trans (hh.trans (add_assoc i 1 1))))
      exact vertex_score_neg H (i+1) i hi₁ hi₂
    · exact vertex_score_neg H (i+1) 0 h₁ h₂
  have hright : 0 < e * determinant x t p := by
    rw [determinant_cyclic p x t]
    apply oriented_det_pos (H.line i) e (H.start_mem i) (H.end_mem i) _ _ hpa
    · have hi₂ : i+1+1 ≠ i := by
        intro hh
        have hn : (1 : Fin 6) + 1 ≠ 0 := by decide +kernel
        exact hn (add_left_cancel ((add_assoc i 1 1).symm.trans (hh.trans (add_zero i).symm)))
      have hi₁ : i+1+1 ≠ i+1 := by
        intro hh
        have hn : (1 : Fin 6) ≠ 0 := by decide +kernel
        exact hn (add_left_cancel (hh.trans (add_zero (i+1)).symm))
      exact vertex_score_neg H i (i+1+1) hi₂ hi₁
    · exact vertex_score_neg H i 0 h₀ h₁
  have hv := determinant_vertices x a p (mul_ne_zero_iff.mp (ne_of_gt hbase)).2
  have hxt : x ≠ t := fun hh => h₁ ((H.injective_vertex hh).symm)
  have hh := corner_eq_increase hv.1 hxt hv.2.1 hleft.le hbase.le hright
  change corner x a t + corner x t p = corner x p a
  rw [corner_comm x p a, hh]
  ring

theorem fan_angles_partition (H : RightAngledHexagon) :
    ∑ i : Fin 4, fanAngles H i =
      ∑ i : Fin 6, corner (H.vertex (i + 1)) (H.vertex i) (H.vertex (i + 1 + 1)) := by
  let v := H.vertex
  have h₂ : corner (v 2) (v 3) (v 0) + corner (v 2) (v 0) (v 1) =
      corner (v 2) (v 1) (v 3) :=
    internal_corner_partition H 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h₃ : corner (v 3) (v 4) (v 0) + corner (v 3) (v 0) (v 2) =
      corner (v 3) (v 2) (v 4) :=
    internal_corner_partition H 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h₄ : corner (v 4) (v 5) (v 0) + corner (v 4) (v 0) (v 3) =
      corner (v 4) (v 3) (v 5) :=
    internal_corner_partition H 3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h₀ := apex_angles_partition H
  change corner (v 0) (v 1) (v 2) + corner (v 0) (v 2) (v 3) +
    corner (v 0) (v 3) (v 4) + corner (v 0) (v 4) (v 5) = corner (v 0) (v 1) (v 5) at h₀
  rw [Fin.sum_univ_four, Fin.sum_univ_six]
  change
    (corner (v 0) (v 1) (v 2) + corner (v 1) (v 2) (v 0) + corner (v 2) (v 0) (v 1)) +
    (corner (v 0) (v 2) (v 3) + corner (v 2) (v 3) (v 0) + corner (v 3) (v 0) (v 2)) +
    (corner (v 0) (v 3) (v 4) + corner (v 3) (v 4) (v 0) + corner (v 4) (v 0) (v 3)) +
    (corner (v 0) (v 4) (v 5) + corner (v 4) (v 5) (v 0) + corner (v 5) (v 0) (v 4)) =
    corner (v 1) (v 0) (v 2) + corner (v 2) (v 1) (v 3) +
    corner (v 3) (v 2) (v 4) + corner (v 4) (v 3) (v 5) +
    corner (v 5) (v 4) (v 0) + corner (v 0) (v 5) (v 1)
  rw [corner_comm (v 1) (v 2) (v 0), corner_comm (v 5) (v 0) (v 4),
    corner_comm (v 0) (v 5) (v 1)]
  linarith only [h₀, h₂, h₃, h₄]

end Bolza.HyperbolicPolygons.FanAngles
