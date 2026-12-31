/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Mathlib.Topology.Path
import Mathlib.Topology.Order.DenselyOrdered

@[expose] public section
set_option autoImplicit false

namespace Bolza.PeakTraceLemmasPathClosure

open Set

/-- The whole continuous path lies in the closure of any set containing
its open part. This keeps the actual endpoints when taking closures. -/
theorem range_subset_closure_of_open_part {Y : Type*} [TopologicalSpace Y]
    {x y : Y} (P : Path x y) {B : Set Y}
    (h : ∀ t ∈ Ioo (0 : unitInterval) 1, P t ∈ B) :
    range P ⊆ closure B := by
  have hsub : P '' Ioo (0 : unitInterval) 1 ⊆ B := by
    rintro _ ⟨t, ht, rfl⟩
    exact h t ht
  rintro _ ⟨t, rfl⟩
  have ht : t ∈ closure (Ioo (0 : unitInterval) 1) := by
    rw [closure_Ioo zero_ne_one]
    exact t.property
  exact closure_mono hsub (mem_closure_image P.continuous.continuousAt ht)

end Bolza.PeakTraceLemmasPathClosure
