/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.TorusTwoHoledCutMeshDefect
import Bolza.TorusTwoHoledCutMeshArea
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaFourBankEuler

open MeasureTheory Model Geodesics
open CutTopologyCoreEuler (eulerCount)
open TorusTwoHoledCutPieces (boundaryCount)
open TorusTwoHoledCutMeshCore TorusTwoHoledCutMeshArea TorusTwoHoledCutMeshDefect
open scoped BigOperators

variable {S : GenusTwo} {c₀ α : SimpleGeodesic S.val}
variable {D : Pieces c₀ α} {k : Fin D.count}

/-- Four banks force capped Euler count two on the same realized mesh:
its area is at most the total area, and the capped mesh has Euler count
at most two by tree–cotree counting. -/
theorem capped_euler_eq_two (T : PieceMesh D k) (hb : boundaryCount D.incident k = 4) :
    (T.v : ℤ) - (T.e : ℤ) + (T.f : ℤ) + (boundaryCount D.incident k : ℤ) = 2 := by
  have harea : (PaperSkeleton.Model.volume S.val).real (D.side k) ≤ 4 * Real.pi := by
    rw [← sideArea_sum D]
    exact Finset.single_le_sum (f := fun j => (PaperSkeleton.Model.volume S.val).real (D.side j))
      (fun j _ => (sideArea_pos D j).le) (Finset.mem_univ k)
  rw [area_eq_neg_two_pi_mul_euler T] at harea
  have hlower : (-2 : ℝ) ≤ (eulerCount T.cw : ℝ) := by
    by_contra! h
    have hm := mul_lt_mul_of_pos_left h (mul_pos (by norm_num : (0 : ℝ) < 2) Real.pi_pos)
    nlinarith only [hm, harea]
  have hlower' : (-2 : ℤ) ≤ eulerCount T.cw := by exact_mod_cast hlower
  have hupper := capped_euler_le_two T
  rw [hb] at hupper
  have he : eulerCount T.cw = -2 := by
    have hupper' : eulerCount T.cw + 4 ≤ 2 := hupper
    linarith
  rw [← euler_eq_mesh_counts T, he, hb] <;> norm_num

end Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaFourBankEuler
