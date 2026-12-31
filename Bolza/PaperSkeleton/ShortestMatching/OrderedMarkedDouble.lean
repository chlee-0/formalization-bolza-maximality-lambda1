/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.Ac0066BersCompactAlternative
import Bolza.PaperSkeleton.ShortestMatching.OrderedSlits

/-! Obtain the ordered cuff window while carrying the minimizing matching
and its labelled traces on the physical theta double. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.ShortestMatching.OrderedMarkedDouble

open Set Model Theta
open BersDraft.Hyperelliptic BersDraft.HyperellipticQuotientBasic
open BersDraft.HyperellipticQuotientThetaSwapModel (thetaHyperelliptic)
open ThetaFamily.DoubleDecomposition.CuffCurve (closedDoubleCuff)
open ThetaFamily.Symmetry.ClosedDoubleFamily (closedDoubleFamily)
open MatchedPants (Slits slitLengths exists_marked_double)
open OrderedSlits (exists_ordered_shortest_slits)
open Uncrossing (matchingCost)

/-- Realize the sorted shortest matching with the same labels on its
physical cuffs. The systole premise supplies the cuff window. -/
theorem exists_ordered_marked_window (X : GenusTwo)
    (hsys : (273 / 100 : ℝ) < (Model.systole X.val).toReal) :
    ∃ (h : Hyperelliptic X) (ends : Fin 3 × Fin 2 ≃ ↥(fixedPoints h)) (slits : Slits h ends),
      (∀ other, matchingCost h ends ≤ matchingCost h other) ∧
      (∀ i, (slits i).length = dist (project h (ends (i, 0)).val) (project h (ends (i, 1)).val)) ∧
      (Pairwise fun i j => Disjoint (range (slits i).path) (range (slits j).path)) ∧
      let l := slitLengths slits
      Monotone l.val ∧ (∀ i, 273 / 100 < l.val i ∧ l.val i < 1317 / 250) ∧
      ∃ (t : Triple) (e : @IsometryEquiv X.val.carrier (closedDoubleFamily l t).val.carrier
        (intrinsicPseudoMetric X.val) (intrinsicPseudoMetric (closedDoubleFamily l t).val))
        (Q : Space h ≃ₜ Space (thetaHyperelliptic l t)),
        let g := @IsometryEquiv.toEquiv X.val.carrier (closedDoubleFamily l t).val.carrier
          (intrinsicPseudoMetric X.val) (intrinsicPseudoMetric (closedDoubleFamily l t).val) e
        (∀ x, g (h.ι x) = (thetaHyperelliptic l t).ι (g x)) ∧
        (∀ x, Q (project h x) = project (thetaHyperelliptic l t) (g x)) ∧
        ∀ i, (g '' (project h ⁻¹' range (slits i).path) = range (closedDoubleCuff l t i).path) ∧
          Q '' range (slits i).path =
            project (thetaHyperelliptic l t) '' range (closedDoubleCuff l t i).path := by
  obtain ⟨h⟩ := BersDraft.HyperellipticExistence.exists_hyperelliptic X
  obtain ⟨ends, slits, hmin, hlen, hdis, horder⟩ := exists_ordered_shortest_slits h
  refine ⟨h, ends, slits, hmin, hlen, hdis, horder, ?_, exists_marked_double slits hdis⟩
  intro i
  exact Ac0066BersCompactAlternative.shortest_slit_length (slits i) hsys (hlen i)

end Bolza.PaperSkeleton.ShortestMatching.OrderedMarkedDouble

#print axioms Bolza.PaperSkeleton.ShortestMatching.OrderedMarkedDouble.exists_ordered_marked_window
