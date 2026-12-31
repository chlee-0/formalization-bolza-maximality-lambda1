/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.TorusTwoHoledCutMeshCore
public import Bolza.TorusTwoHoledCutMeshBanks
import Bolza.TorusTwoHoledCutMeshArea
import Bolza.TorusTwoHoledCutMeshDefect
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Lean.Elab.Tactic.Omega

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.TorusTwoHoledCutMeshEuler

open Set Topology MeasureTheory
open PaperSkeleton.Model PaperSkeleton.Geodesics
open PaperSkeleton.BersDraft.CutTopologyCoreEuler (eulerCount)
open TorusTwoHoledGeomMinimum TorusTwoHoledCutPieces TorusTwoHoledCutMeshCore
open TorusTwoHoledCutMeshArea TorusTwoHoledCutMeshDefect
open scoped BigOperators

variable {S : GenusTwo} {c₀ α : SimpleGeodesic S.val}

/-- Orientable capped parity concerns the same realized two-cut mesh.
The mesh incidence and star data determine the remaining Euler inputs. -/
def TwoCutMeshData : Prop :=
  ∀ (S : GenusTwo) (c₀ α : SimpleGeodesic S.val), α ∈ alphaFamily c₀ →
    ∃ D : Pieces c₀ α, ∀ k, ∃ T : PieceMesh D k,
      Even (eulerCount T.cw + (boundaryCount D.incident k : ℤ))

theorem pieceEuler_negative {D : Pieces c₀ α} {k : Fin D.count} (T : PieceMesh D k) :
    eulerCount T.cw < 0 := by
  have hp := sideArea_pos D k
  rw [area_eq_neg_two_pi_mul_euler T] at hp
  have hfactor : (-2 : ℝ) * Real.pi < 0 := mul_neg_of_neg_of_pos (by norm_num) Real.pi_pos
  have hn : (eulerCount T.cw : ℝ) < 0 := by
    by_contra! h
    exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg hfactor.le h)) hp
  exact_mod_cast hn

theorem pieceEuler_sum (D : Pieces c₀ α) (T : ∀ k, PieceMesh D k) :
    (∑ k, eulerCount (T k).cw) = -2 := by
  have hs : (∑ k, (PaperSkeleton.Model.volume S.val).real (D.side k)) =
      ∑ k, -2 * Real.pi * (eulerCount (T k).cw : ℝ) :=
    Finset.sum_congr rfl (fun k _ => area_eq_neg_two_pi_mul_euler (T k))
  rw [sideArea_sum D, ← Finset.mul_sum, ← Int.cast_sum] at hs
  have hfactor : (-2 : ℝ) * Real.pi ≠ 0 := mul_ne_zero (by norm_num) Real.pi_pos.ne'
  have he : ((∑ k, eulerCount (T k).cw : ℤ) : ℝ) = -2 := by
    apply mul_left_cancel₀ hfactor
    linear_combination -hs
  exact_mod_cast he

/-- The tree–cotree inequality and capped parity give a nonnegative
genus parameter for the Euler calculation. -/
theorem pieceEuler_formula {D : Pieces c₀ α} {k : Fin D.count} (T : PieceMesh D k)
    (hEven : Even (eulerCount T.cw + (boundaryCount D.incident k : ℤ))) :
    ∃ g : ℕ, eulerCount T.cw = 2 - 2 * (g : ℤ) - (boundaryCount D.incident k : ℤ) := by
  have hle := capped_euler_le_two T
  obtain ⟨m, hm⟩ := hEven
  have hg : 0 ≤ (1 : ℤ) - m := by omega
  refine ⟨(1 - m).toNat, ?_⟩
  have hcast := Int.toNat_of_nonneg hg
  omega

/-- Supply every Euler field from the realized mesh and the parity of
its capped Euler count. -/
def eulerPieces (D : Pieces c₀ α) (T : ∀ k, PieceMesh D k)
    (hEven : ∀ k, Even (eulerCount (T k).cw + (boundaryCount D.incident k : ℤ))) :
    EulerPieces c₀ α :=
  {
    collars := D.collars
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
    cover := D.cover
    compress := D.compress
    pieceBoundary := D.pieceBoundary
    sideFrontier := D.sideFrontier
    cw := fun k => (T k).cw
    finiteCells := fun k => (T k).finiteCells
    dimension := fun k => (T k).dimension
    genus := fun k => (pieceEuler_formula (T k) (hEven k)).choose
    eulerSum := pieceEuler_sum D T
    eulerFormula := fun k => (pieceEuler_formula (T k) (hEven k)).choose_spec
    eulerNegative := fun k => pieceEuler_negative (T k)
    boundaryPositive := TorusTwoHoledCutMeshBanks.boundaryCount_pos D }

theorem twoCutEulerData_of_mesh (hMesh : TwoCutMeshData) : TwoCutEulerData := by
  classical
  intro S c₀ α hd
  obtain ⟨D, hD⟩ := hMesh S c₀ α hd
  choose T hEven using hD
  exact ⟨eulerPieces D T hEven⟩

end Bolza.TorusTwoHoledCutMeshEuler
