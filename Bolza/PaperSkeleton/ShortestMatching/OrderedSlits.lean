/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.ShortestMatching.MatchedPants
import Bolza.PaperSkeleton.ShortestMatching.Uncrossing
import Mathlib.Data.Fin.Tuple.Sort

/-! Order the minimizing slits before taking the marked theta double.
The marking can then use the same cuff labels as the compact region. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.ShortestMatching.OrderedSlits

open Set Model
open BersDraft.Hyperelliptic BersDraft.HyperellipticQuotientBasic
open MatchedPants (Slits slitLengths)
open Uncrossing (matchingCost exists_shortest_disjoint_matching)

theorem exists_ordered_shortest_slits {X : GenusTwo} (h : Hyperelliptic X) :
    ∃ (ends : Fin 3 × Fin 2 ≃ ↥(fixedPoints h)) (slits : Slits h ends),
      (∀ other, matchingCost h ends ≤ matchingCost h other) ∧
      (∀ i, (slits i).length = dist (project h (ends (i, 0)).val) (project h (ends (i, 1)).val)) ∧
      (Pairwise fun i j => Disjoint (range (slits i).path) (range (slits j).path)) ∧
      Monotone (slitLengths slits).val := by
  obtain ⟨ends, slits, hmin, hlen, hdis⟩ := exists_shortest_disjoint_matching h
  let σ := Tuple.sort (slitLengths slits).val
  let orderedEnds := (Equiv.prodCongr σ (Equiv.refl (Fin 2))).trans ends
  let orderedSlits : Slits h orderedEnds := fun i => slits (σ i)
  have hcost : matchingCost h orderedEnds = matchingCost h ends :=
    Equiv.sum_comp σ (fun i => dist (project h (ends (i, 0)).val) (project h (ends (i, 1)).val))
  exact ⟨orderedEnds, orderedSlits, fun other => hcost.le.trans (hmin other),
    fun i => hlen (σ i), fun i j hij => hdis (σ.injective.ne hij),
    Tuple.monotone_sort (slitLengths slits).val⟩

end Bolza.PaperSkeleton.ShortestMatching.OrderedSlits

#print axioms Bolza.PaperSkeleton.ShortestMatching.OrderedSlits.exists_ordered_shortest_slits
