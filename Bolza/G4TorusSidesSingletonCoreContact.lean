/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.G4TorusSidesPuncturedLift
public import Bolza.G4AmbientBridgeCylinder
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Order.IntermediateValue

@[expose] public section
set_option autoImplicit false

namespace Bolza.G4TorusSidesSingletonCoreContact

open Set G4AmbientBridgeCylinder
open G4TorusSidesPuncturedLift (punctured_loop_preconnected)

/-- If there is at most one core contact, the entire lifted loop
lies in a closed half-cylinder. -/
theorem lies_on_one_side_of_single_core_contact {z : Cylinder} (Q : Path z z)
    (hQ : InjOn Q {t : unitInterval | (t : ℝ) < 1}) {w : Cylinder}
    (hw : w ∈ range Q) (hw₀ : w.1 = 0)
    (honly : ∀ v ∈ range Q, v.1 = 0 → v = w) :
    (∀ v ∈ range Q, v.1 ≤ 0) ∨ (∀ v ∈ range Q, 0 ≤ v.1) := by
  let S := Prod.fst '' (range Q \ {w})
  have hS : IsPreconnected S :=
    (punctured_loop_preconnected Q hQ hw).image Prod.fst continuous_fst.continuousOn
  by_cases h : (S ∩ Ioi (0 : ℝ)).Nonempty
  · have hcover : S ⊆ Ioi (0 : ℝ) ∪ Iio 0 := by
      rintro _ ⟨v, hv, rfl⟩
      rcases lt_trichotomy 0 v.1 with hlt | he | hgt
      · exact Or.inl hlt
      · exact (hv.2 (mem_singleton_iff.mpr (honly v hv.1 he.symm))).elim
      · exact Or.inr hgt
    have hdis : Disjoint (Ioi (0 : ℝ)) (Iio 0) :=
      disjoint_left.mpr (fun _ h₁ h₂ => lt_asymm h₁ h₂)
    have hsub := hS.subset_left_of_subset_union isOpen_Ioi isOpen_Iio hdis hcover h
    refine Or.inr (fun v hv => ?_)
    by_cases hve : v = w
    · rw [hve, hw₀]
    · exact (show 0 < v.1 from hsub ⟨v, ⟨hv, fun hs => hve (mem_singleton_iff.mp hs)⟩, rfl⟩).le
  · refine Or.inl (fun v hv => ?_)
    by_cases hve : v = w
    · rw [hve, hw₀]
    · exact le_of_not_gt (fun hlt =>
        h ⟨v.1, ⟨v, ⟨hv, fun hs => hve (mem_singleton_iff.mp hs)⟩, rfl⟩, hlt⟩)

end Bolza.G4TorusSidesSingletonCoreContact
