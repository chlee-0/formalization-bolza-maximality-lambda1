/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientMixedSeparation
import Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientCommonSeparator

noncomputable section
set_option autoImplicit false

namespace Bolza.PeakRegular.FaceMatchingIncidence

open Set PaperSkeleton.Model PaperSkeleton.Theta
open PaperSkeleton.MetricPants.ActualCollars PaperSkeleton.BersDraft.Incidence
open PaperSkeleton.BersDraft.Hyperelliptic
open PaperSkeleton.BersDraft.HyperellipticQuotientBasic
open PaperSkeleton.BersDraft.HyperellipticQuotientMixedSeparation
open PaperSkeleton.BersDraft.HyperellipticQuotientCommonSeparator

/-- A one-mixed cut has a separating cuff. An invariant cuff with a
fixed point cannot be that cuff. -/
theorem all_mixed_of_invariant_fixed_cuffs {X : GenusTwo} {l : Lengths}
    {P : PantsDecomposition X l} (A : Collars P) (h : Hyperelliptic X)
    (hdata : ∀ i, h.ι '' range (P.curves i).path = range (P.curves i).path ∧
      (fixedPoints h ∩ range (P.curves i).path).Nonempty) :
    ∀ i, Mixed A i := by
  rcases mixed_cases A with hall | ⟨j, hj⟩
  · exact hall
  · have hsep := one_mixed_cuff_separating A j hj
    have hd := invariant_separating_fixedFree h (P.curves j) hsep (hdata j).1
    obtain ⟨p, hp, hc⟩ := (hdata j).2
    exact (disjoint_left.mp hd hp hc).elim

end Bolza.PeakRegular.FaceMatchingIncidence
