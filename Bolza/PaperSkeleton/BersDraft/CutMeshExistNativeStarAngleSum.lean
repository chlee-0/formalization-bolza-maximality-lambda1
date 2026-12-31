/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutMeshExistNativeStarRegion
import Bolza.ThinPartAngularMeasure
import Mathlib.MeasureTheory.Measure.AEDisjoint
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshExistNativeStarAngleSum

open Set Metric Topology MeasureTheory
open ThinPartFanTriangles ThinPartTriangleSquare ThinPartTriangleDirections
open ThinPartAngularFan ThinPartAngularMeasure
open CutMeshExistStrictTriangleRays CutMeshExistNativeStarRegion
open scoped UpperHalfPlane BigOperators ENNReal

theorem starDirections_measure (normal : Option Real.Angle) :
    (volume : Measure Real.Angle) (starDirections normal) =
      ENNReal.ofReal (if normal.isSome then Real.pi else 2 * Real.pi) := by
  cases normal with
  | none =>
    exact @AddCircle.measure_univ (2 * Real.pi) ⟨Real.two_pi_pos⟩
  | some ν =>
    letI periodPositive : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
    change (volume : Measure (AddCircle (2 * Real.pi)))
      (closedBall ν (Real.pi / 2)) = ENNReal.ofReal Real.pi
    have h := AddCircle.volume_closedBall (T := 2 * Real.pi) (x := ν) (Real.pi / 2)
    have hmul : 2 * (Real.pi / 2) = Real.pi := by ring
    rw [hmul, min_eq_right (by linarith [Real.pi_pos] : Real.pi ≤ 2 * Real.pi)] at h
    exact h

/-- The sum of the actual native corners of a finite local star is π on
a geodesic boundary and 2π in an interior chart. The input is local coverage
by the native triangles and disjointness of their open interiors. -/
theorem corner_sum_of_native_star {ι : Type*} [Fintype ι] (x : ℍ) (p q : ι → ℍ)
    (normal : Option Real.Angle) {r : ℝ} (hr : 0 < r)
    (hd : ∀ i, determinant x (p i) (q i) ≠ 0)
    (hdis : Pairwise (fun i j => Disjoint (interior (triangle x (p i) (q i)))
      (interior (triangle x (p j) (q j)))))
    (hcover : ∀ u ∈ ball x r, (∃ i, u ∈ triangle x (p i) (q i)) ↔ u ∈ starRegion x normal) :
    (∑ i, corner x (p i) (q i)) = if normal.isSome then Real.pi else 2 * Real.pi := by
  have hp : Pairwise (fun i j => AEDisjoint (volume : Measure Real.Angle)
      (angularCone x (p i) (q i)) (angularCone x (p j) (q j))) := by
    intro i j hij
    exact (angularCone_inter_finite (hd i) (hd j) (hdis hij)).measure_zero volume
  have h := measure_iUnion₀ hp
    (fun i => (angularCone_closed x (p i) (q i) (hd i)).measurableSet.nullMeasurableSet)
  rw [angularCones_eq_starDirections x p q normal hr hcover, starDirections_measure] at h
  simp_rw [angularCone_measure x _ _ (hd _)] at h
  rw [tsum_fintype] at h
  have hre := congrArg ENNReal.toReal h
  have hn : 0 ≤ if normal.isSome then Real.pi else 2 * Real.pi := by
    split <;> linarith [Real.pi_pos]
  rw [ENNReal.toReal_ofReal hn, ENNReal.toReal_sum (fun _ _ => ENNReal.ofReal_ne_top)] at hre
  simpa only [ENNReal.toReal_ofReal (Real.arccos_nonneg _), corner] using hre.symm

end Bolza.PaperSkeleton.BersDraft.CutMeshExistNativeStarAngleSum
