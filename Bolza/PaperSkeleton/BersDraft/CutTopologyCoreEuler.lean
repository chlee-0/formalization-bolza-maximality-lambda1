/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutTopologyCutCore
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutTopologyCoreEuler

open Set Topology Model Geodesics CutTopologyCuffCylinder CutTopologyCutCore
open scoped BigOperators

def eulerCount {M : Type} [TopologicalSpace M] (K : CWComplex (univ : Set M)) : ℤ :=
  (Nat.card (K.cell 0) : ℤ) - Nat.card (K.cell 1) + Nat.card (K.cell 2)

/-- Euler transfer from compatible cell counts. Each annular strip contributes
as many relative two-cells as relative one-cells. -/
theorem coreEulerSum_of_compatible_counts {X : GenusTwo} {c : Fin 3 → SimpleGeodesic X.val}
    {A : CuffCollars c} (C : CutCore A) (KX : CWComplex (univ : Set X.val.carrier))
    (K : ∀ k, CWComplex (univ : Set (C.piece k)))
    (hfinite : ∀ n, Finite (KX.cell n)) (hdim : ∀ n, IsEmpty (KX.cell (n + 3))) (extra : ℕ)
    (h0 : Nat.card (KX.cell 0) = ∑ k, Nat.card ((K k).cell 0))
    (h1 : Nat.card (KX.cell 1) = (∑ k, Nat.card ((K k).cell 1)) + extra)
    (h2 : Nat.card (KX.cell 2) = (∑ k, Nat.card ((K k).cell 2)) + extra) :
    (∑ k, eulerCount (K k)) = -2 := by
  have hEuler := X.property X.val.carrier (Homeomorph.refl _) KX hfinite hdim
  have hs0 : (Nat.card (KX.cell 0) : ℤ) = ∑ k, (Nat.card ((K k).cell 0) : ℤ) := by
    rw [h0, Nat.cast_sum]
  have hs1 : (Nat.card (KX.cell 1) : ℤ) = (∑ k, (Nat.card ((K k).cell 1) : ℤ)) + extra := by
    rw [h1, Nat.cast_add, Nat.cast_sum]
  have hs2 : (Nat.card (KX.cell 2) : ℤ) = (∑ k, (Nat.card ((K k).cell 2) : ℤ)) + extra := by
    rw [h2, Nat.cast_add, Nat.cast_sum]
  rw [hs0, hs1, hs2] at hEuler
  simp only [eulerCount, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  calc
    _ = (∑ k, (Nat.card ((K k).cell 0) : ℤ)) -
        ((∑ k, (Nat.card ((K k).cell 1) : ℤ)) + extra) +
        ((∑ k, (Nat.card ((K k).cell 2) : ℤ)) + extra) := by ring
    _ = 2 - 2 * ((2 : ℕ) : ℤ) := hEuler
    _ = -2 := by norm_num

end Bolza.PaperSkeleton.BersDraft.CutTopologyCoreEuler
