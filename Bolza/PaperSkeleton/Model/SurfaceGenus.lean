/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Mathlib.Topology.CWComplex.Classical.Basic

namespace Bolza

open Topology

/-- Mathlib has no definition of the genus of a surface. Use the Euler characteristic
`2 - 2 * g` of finite two-dimensional CW presentations. -/
def HasGenus (N : Type) [TopologicalSpace N] (g : ℕ) : Prop :=
  ∀ (Y : Type) [TopologicalSpace Y], Y ≃ₜ N →
    ∀ K : CWComplex (Set.univ : Set Y),
    (∀ n, Finite (K.cell n)) → (∀ n, IsEmpty (K.cell (n + 3))) →
    (Nat.card (K.cell 0) : ℤ) - Nat.card (K.cell 1) + Nat.card (K.cell 2) =
      2 - 2 * (g : ℤ)

end Bolza
