/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.BersDraft.Incidence
import Bolza.PaperSkeleton.MetricPants.ActualSideClosureLabels

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.ClosedDoubleRealizeIncidence

open Set Topology Model Theta Incidence
open MetricPants.ActualCollars MetricPants.ActualSideClosureLabels

/-- The cuff lies on the frontier of the side opposite its first half-collar.
The open tube therefore places the second half-collar on that opposite side. -/
theorem mixed_of_full_frontier {X : GenusTwo} {l : Lengths} {P : PantsDecomposition X l}
    (A : Collars P) (hfront : ∀ b, frontier (P.side b) = ⋃ i, range (P.curves i).path)
    (i : Fin 3) : Mixed A i := by
  obtain ⟨⟨⟨j, s⟩, hs⟩, hji⟩ :=
    adjacent_label_surjective (A := A) (hfront (!(tag A (i, false)))) i
  change j = i at hji
  subst j
  have ht := (tag_iff A (i, s) (!(tag A (i, false)))).mpr hs
  intro hsame
  have he : tag A (i, s) = tag A (i, false) := by
    cases s
    · rfl
    · exact hsame.symm
  rw [he] at ht
  cases h : tag A (i, false) <;> simp [h] at ht

end Bolza.PaperSkeleton.BersDraft.ClosedDoubleRealizeIncidence
