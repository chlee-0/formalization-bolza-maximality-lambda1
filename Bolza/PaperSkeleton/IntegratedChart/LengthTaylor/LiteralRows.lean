/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.IntegratedChart.LengthTaylor
import Bolza.KYBall.KYLegendreLiteralSymmetry
import Bolza.KYBall.KYNativeZLegendre

/-! Convert an ordered dyadic Legendre table to the descending row order
used by the reduced length rule. The table and its order proof are inputs. -/

set_option autoImplicit false

namespace Bolza.PaperSkeleton.IntegratedChart.LengthTaylor.LiteralRows

open Bolza.KYBall.KYLegendreDyadicRows (Row radius rootDen bandDen)
open Bolza.KYBall.KYLegendreLiteralSymmetry (Fits Ordered lower upper)
open Bolza.KYBall.KYNativeZLegendre (gauss)
open Bolza.KYBall.KYNativeZQuadrature (Rule)
open Bolza.ThinPartVertexGaussModes (mode rule)
open Bolza.ThinPartVertexLegendreRoots (nodes)
open Bolza.ThinPartVertexLegendreQuadrature (weight)
open scoped BigOperators

def entry (r : Row) : ℤ × ℤ × ℤ := (r.c, r.wlo, r.whi)

def descending (rows : Fin 23 → Row) : List (ℤ × ℤ × ℤ) :=
  (List.ofFn fun i : Fin 23 => i).map fun i => entry (rows i.rev)

private theorem fit_of_row {r : Row} {j : Fin 23} (h : Fits 23 r j) :
    Fit (entry r) (nodes 23 j) (weight 23 (nodes 23) j) := by
  simp only [Fits, lower, upper, Row.center, radius, rootDen, bandDen,
    Row.weightLo, Row.weightHi] at h
  push_cast at h
  rw [Fit, entry]
  norm_num at h ⊢
  exact h

/-- The same reversal on row indices and rule indices preserves each
certified pair of node and weight intervals. -/
theorem fit_descending {rows : Fin 23 → Row} {σ : Equiv.Perm (Fin 23)}
    (h : Ordered 23 rows σ) :
    List.Forall₂ (fun r i =>
      Fit r ((gauss 23 (by decide)).nodes ((Fin.revPerm.trans σ) i))
        ((gauss 23 (by decide)).weights ((Fin.revPerm.trans σ) i)))
      (descending rows) (List.ofFn fun i : Fin 23 => i) := by
  rw [descending, List.forall₂_map_left_iff, List.forall₂_same]
  intro i _
  exact fit_of_row (h.1 i.rev)

/-- Apply a common permutation to the nodes and weights while transporting
the reflection and preserving the exact rule sums. -/
noncomputable def reorder {n : ℕ} (Q : Rule n) (σ : Equiv.Perm (Fin n)) : Rule n where
  nodes i := Q.nodes (σ i)
  weights i := Q.weights (σ i)
  nodes_mem i := Q.nodes_mem (σ i)
  weights_nonneg i := Q.weights_nonneg (σ i)
  weights_sum := (Equiv.sum_comp σ Q.weights).trans Q.weights_sum
  reflection := σ.trans (Q.reflection.trans σ.symm)
  node_reflection i := by
    simpa using Q.node_reflection (σ i)
  weight_reflection i := by
    simpa using Q.weight_reflection (σ i)
  two_le := Q.two_le
  exact_even k hk := by
    rw [Q.exact_even k hk]
    unfold rule
    exact (Equiv.sum_comp σ (fun i => Q.weights i * mode (2 * k) (Q.nodes i))).symm

/-- The finite trial checks take an ordinary rule whose own index order
matches the descending rows. -/
theorem fit_reordered_gauss {rows : Fin 23 → Row} {σ : Equiv.Perm (Fin 23)}
    (h : Ordered 23 rows σ) :
    let Q := reorder (gauss 23 (by decide)) (Fin.revPerm.trans σ)
    List.Forall₂ (fun r i => Fit r (Q.nodes i) (Q.weights i))
      (descending rows) (List.ofFn fun i : Fin 23 => i) :=
  fit_descending h

end Bolza.PaperSkeleton.IntegratedChart.LengthTaylor.LiteralRows

#print axioms Bolza.PaperSkeleton.IntegratedChart.LengthTaylor.LiteralRows.fit_descending
#print axioms Bolza.PaperSkeleton.IntegratedChart.LengthTaylor.LiteralRows.fit_reordered_gauss
