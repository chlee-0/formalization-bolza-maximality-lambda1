/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.BersDraft.Restore

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientMixedSeparation

open Set Model Theta
open MetricPants.ActualCollars Incidence Restore

variable {X : GenusTwo} {l : Lengths} {D : PantsDecomposition X l}

theorem restored_complement_of_one_mixed (A : Collars D) (j : Fin 3)
    (hj : ∀ i, Mixed A i ↔ i = j) :
    restored A false ∪ restored A true = (range (D.curves j).path)ᶜ := by
  have he : remaining A = range (D.curves j).path := by
    ext x
    constructor
    · rintro ⟨i, hi, hx⟩
      obtain rfl := (hj i).mp hi
      exact hx
    · exact fun hx => ⟨j, (hj j).mpr rfl, hx⟩
  rw [restored_complement, he]

/-- Restore each loop cuff to the side that contains both of its signed
half-collars. The two open restored sides split the mixed-cuff complement. -/
theorem one_mixed_cuff_separating (A : Collars D) (j : Fin 3)
    (hj : ∀ i, Mixed A i ↔ i = j) :
    ¬ IsPreconnected (range (D.curves j).path)ᶜ := by
  intro hc
  have hcov := restored_complement_of_one_mixed A j hj
  obtain ⟨p, hp⟩ := (restored_connected A false).nonempty
  obtain ⟨q, hq⟩ := (restored_connected A true).nonempty
  have hp' : p ∈ (range (D.curves j).path)ᶜ := by rw [← hcov]; exact Or.inl hp
  have hq' : q ∈ (range (D.curves j).path)ᶜ := by rw [← hcov]; exact Or.inr hq
  have hleft := hc.subset_left_of_subset_union (restored_open A false)
    (restored_open A true) (restored_disjoint A) hcov.symm.subset ⟨p, hp', hp⟩
  exact Set.disjoint_left.mp (restored_disjoint A) (hleft hq') hq

end Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientMixedSeparation
