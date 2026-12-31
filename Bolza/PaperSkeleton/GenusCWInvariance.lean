/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.FiniteCWType
import Mathlib.Tactic.NormNum

public section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.GenusCWInvariance

open Topology

universe u

private theorem empty_from_three {Y : Type u} [TopologicalSpace Y]
    (K : CWComplex (Set.univ : Set Y)) (hEmpty : ∀ n, IsEmpty (K.cell (n + 3)))
    (n : ℕ) (hn : 3 ≤ n) : IsEmpty (K.cell n) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact hEmpty m

private theorem finite_of_cells {Y : Type u} [TopologicalSpace Y]
    [K : CWComplex (Set.univ : Set Y)] (hFinite : ∀ n, Finite (K.cell n))
    (hEmpty : ∀ n, IsEmpty (K.cell (n + 3))) : RelCWComplex.Finite (Set.univ : Set Y) where
  eventually_isEmpty_cell := Filter.eventually_atTop.2 ⟨3, empty_from_three K hEmpty⟩
  finite_cell := hFinite

private theorem cwEulerChar_eq_count {Y : Type u} [TopologicalSpace Y]
    [K : CWComplex (Set.univ : Set Y)] (hEmpty : ∀ n, IsEmpty (K.cell (n + 3))) :
    TauCeti.cwEulerChar (Set.univ : Set Y) =
      (Nat.card (K.cell 0) : ℤ) - Nat.card (K.cell 1) + Nat.card (K.cell 2) := by
  rw [TauCeti.cwEulerChar_eq_sum_range (Set.univ : Set Y) (N := 3) (empty_from_three K hEmpty)]
  -- The empty-base relative structure uses the cell indices of K.
  change (Finset.range 3).sum (fun n => (-1 : ℤ) ^ n * (Nat.card (K.cell n) : ℤ)) = _
  norm_num [Finset.sum_range_succ, sub_eq_add_neg]

/-- Two finite CW presentations with cells only through dimension two have the same
alternating count when their Hausdorff spaces are homeomorphic. -/
theorem euler_count_eq {Y Z : Type u} [TopologicalSpace Y] [TopologicalSpace Z] [T2Space Z]
    (e : Y ≃ₜ Z) (K : CWComplex (Set.univ : Set Y)) (L : CWComplex (Set.univ : Set Z))
    (hKFinite : ∀ n, Finite (K.cell n)) (hKEmpty : ∀ n, IsEmpty (K.cell (n + 3)))
    (hLFinite : ∀ n, Finite (L.cell n)) (hLEmpty : ∀ n, IsEmpty (L.cell (n + 3))) :
    (Nat.card (K.cell 0) : ℤ) - Nat.card (K.cell 1) + Nat.card (K.cell 2) =
      (Nat.card (L.cell 0) : ℤ) - Nat.card (L.cell 1) + Nat.card (L.cell 2) := by
  letI hausdorffY : T2Space Y := e.isEmbedding.t2Space
  letI cwY := K
  letI cwZ := L
  letI finiteY := finite_of_cells (K := K) hKFinite hKEmpty
  letI finiteZ := finite_of_cells (K := L) hLFinite hLEmpty
  letI finiteTypeY := TauCeti.FiniteCWType.of_cwComplex (Set.univ : Set Y)
  letI finiteTypeZ := TauCeti.FiniteCWType.of_cwComplex (Set.univ : Set Z)
  have hUniv : (Set.univ : Set Y) ≃ₜ (Set.univ : Set Z) :=
    ((Homeomorph.Set.univ Y).trans e).trans (Homeomorph.Set.univ Z).symm
  calc
    _ = TauCeti.cwEulerChar (Set.univ : Set Y) := (cwEulerChar_eq_count (K := K) hKEmpty).symm
    _ = TauCeti.eulerChar (Set.univ : Set Y) := (TauCeti.eulerChar_cwComplex _).symm
    _ = TauCeti.eulerChar (Set.univ : Set Z) := hUniv.eulerChar_eq
    _ = TauCeti.cwEulerChar (Set.univ : Set Z) := TauCeti.eulerChar_cwComplex _
    _ = _ := cwEulerChar_eq_count (K := L) hLEmpty

end Bolza.PaperSkeleton.GenusCWInvariance
