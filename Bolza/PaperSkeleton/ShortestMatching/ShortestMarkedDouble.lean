/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.BersDraft.HyperellipticExistence
import Bolza.PaperSkeleton.ShortestMatching.MatchedPants
import Bolza.PaperSkeleton.ShortestMatching.Uncrossing

/-! The native shortest matching and its marked theta double. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.ShortestMatching.ShortestMarkedDouble

open Set Model Theta
open BersDraft.Hyperelliptic BersDraft.HyperellipticQuotientBasic
open BersDraft.HyperellipticQuotientThetaSwapModel (thetaHyperelliptic)
open ThetaFamily.DoubleDecomposition.CuffCurve (closedDoubleCuff)
open ThetaFamily.Symmetry.ClosedDoubleFamily (closedDoubleFamily)
open MatchedPants (Slits slitLengths exists_marked_double)
open Uncrossing (matchingCost exists_shortest_disjoint_matching)

/-- A shortest matching on a hyperelliptic quotient determines a marked
theta double of the given surface with the same labelled slit traces and lengths. -/
theorem exists_shortest_marked_double (X : GenusTwo) :
    ∃ (h : Hyperelliptic X) (ends : Fin 3 × Fin 2 ≃ ↥(fixedPoints h)) (slits : Slits h ends),
      (∀ other, matchingCost h ends ≤ matchingCost h other) ∧
      (∀ i, (slits i).length = dist (project h (ends (i, 0)).val) (project h (ends (i, 1)).val)) ∧
      (Pairwise fun i j => Disjoint (range (slits i).path) (range (slits j).path)) ∧
      let l := slitLengths slits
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
  obtain ⟨ends, slits, hmin, hlen, hdis⟩ := exists_shortest_disjoint_matching h
  exact ⟨h, ends, slits, hmin, hlen, hdis, exists_marked_double (h := h) (ends := ends) slits hdis⟩

end Bolza.PaperSkeleton.ShortestMatching.ShortestMarkedDouble

#print axioms Bolza.PaperSkeleton.ShortestMatching.ShortestMarkedDouble.exists_shortest_marked_double
