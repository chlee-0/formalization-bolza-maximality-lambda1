/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutTopologySideTriangles
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutTopologySideGaussBonnet

open Set Topology Model Geodesics
open CutTopologyCuffCylinder CutTopologyCutCore CutTopologyCoreEuler CutTopologyCWInputs
open CutTopologySideArea CutTopologySideTriangles
open scoped BigOperators

variable {X : Surface} {c : Fin 3 → SimpleGeodesic X} {A : CuffCollars c}

/-- The boundary half-stars and boundary edge count supply the boundary
terms in the angle-defect calculation. -/
theorem sideArea_eq_neg_two_pi_mul_euler {C : CutCore A} {k : Fin C.count} {K : PieceCW C k}
    (T : SideTriangleData C k K) :
    sideArea C k = -2 * Real.pi * (eulerCount K.complex : ℝ) := by
  have hv : (Nat.card (K.complex.cell 0) : ℝ) =
      (T.interiorVertices : ℝ) + (T.boundaryVertices : ℝ) := by exact_mod_cast T.vertices
  have he : (Nat.card (K.complex.cell 1) : ℝ) =
      (T.interiorEdges : ℝ) + (T.boundaryEdges : ℝ) := by exact_mod_cast T.edges
  have hi : 3 * (Nat.card (K.complex.cell 2) : ℝ) =
      2 * (T.interiorEdges : ℝ) + (T.boundaryEdges : ℝ) := by exact_mod_cast T.edgeIncidences
  have hb : (T.boundaryEdges : ℝ) = (T.boundaryVertices : ℝ) := by
    exact_mod_cast T.boundaryIncidences
  rw [sideArea_eq_defect_sum T, Finset.sum_sub_distrib, T.starAngles]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    eulerCount, Int.cast_sub, Int.cast_add, Int.cast_natCast, hv, he]
  linear_combination Real.pi * hi - Real.pi * hb

theorem euler_negative_of_sideTriangles {C : CutCore A} {k : Fin C.count} {K : PieceCW C k}
    (T : SideTriangleData C k K) : eulerCount K.complex < 0 := by
  have hp := sideArea_pos C k
  rw [sideArea_eq_neg_two_pi_mul_euler T] at hp
  have hfactor : (-2 : ℝ) * Real.pi < 0 := mul_neg_of_neg_of_pos (by norm_num) Real.pi_pos
  have hn : (eulerCount K.complex : ℝ) < 0 := by
    by_contra! h
    exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg hfactor.le h)) hp
  exact_mod_cast hn

/-- The total Euler count follows from the area of the original surface. -/
theorem eulerSum_of_sideTriangles (Y : GenusTwo) {d : Fin 3 → SimpleGeodesic Y.val}
    {B : CuffCollars d} (C : CutCore B) (K : ∀ k, PieceCW C k)
    (T : ∀ k, SideTriangleData C k (K k)) : (∑ k, eulerCount (K k).complex) = -2 := by
  have hs : (∑ k, sideArea C k) =
      ∑ k, -2 * Real.pi * (eulerCount (K k).complex : ℝ) := by
    apply Finset.sum_congr rfl
    intro k _
    exact sideArea_eq_neg_two_pi_mul_euler (T k)
  rw [sideArea_sum Y C, ← Finset.mul_sum, ← Int.cast_sum] at hs
  have hfactor : (-2 : ℝ) * Real.pi ≠ 0 := mul_ne_zero (by norm_num) Real.pi_pos.ne'
  have he : ((∑ k, eulerCount (K k).complex : ℤ) : ℝ) = -2 := by
    apply mul_left_cancel₀ hfactor
    linear_combination -hs
  exact_mod_cast he

end Bolza.PaperSkeleton.BersDraft.CutTopologySideGaussBonnet
