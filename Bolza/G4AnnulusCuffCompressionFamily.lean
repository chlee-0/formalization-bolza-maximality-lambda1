/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Mathlib.Topology.UnitInterval

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.G4AnnulusCuffCompressionFamily

open Set

variable {C S : Type}

/-- Each labelled chamber uses the angular map of its unique cuff. -/
def chamberCompression (label : C ↪ S) (f : C → unitInterval → unitInterval)
    (s : S) : unitInterval → unitInterval := by
  classical
  exact if hs : s ∈ range label then f (Classical.choose hs) else id

theorem chamberCompression_label (label : C ↪ S) (f : C → unitInterval → unitInterval) (c : C) :
    chamberCompression label f (label c) = f c := by
  classical
  unfold chamberCompression
  split
  · rename_i hs
    have he : Classical.choose hs = c := label.injective (Classical.choose_spec hs)
    rw [he]
  · rename_i hs
    exact (hs (mem_range_self c)).elim

theorem chamberCompression_continuous_monotone (label : C ↪ S)
    (f : C → unitInterval → unitInterval) (hf : ∀ c, Continuous (f c) ∧ Monotone (f c)) (s : S) :
    Continuous (chamberCompression label f s) ∧ Monotone (chamberCompression label f s) := by
  classical
  by_cases hs : s ∈ range label
  · obtain ⟨c, rfl⟩ := hs
    rw [chamberCompression_label]
    exact hf c
  · unfold chamberCompression
    rw [dif_neg hs]
    exact ⟨continuous_id, monotone_id⟩

end Bolza.G4AnnulusCuffCompressionFamily
