/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.ShortestMatching.DevelopedFoldCosts
import Bolza.PaperSkeleton.ShortestMatching.FirstPantLiftTransport

/-! Developed fold costs for the actual shortest marked double. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Bolza.PaperSkeleton.ShortestMatching.MarkedFoldCosts

open Set Model Theta
open BersDraft.Hyperelliptic BersDraft.HyperellipticQuotientBasic
open BersDraft.HyperellipticQuotientThetaSwapModel (thetaHyperelliptic)
open ThetaFamily.CuffCircle (period period_pos)
open ThetaFamily.DoubleDecomposition.CuffCurve (closedDoubleCuff)
open ThetaFamily.OrbitSurface.ConcreteAtlas (thetaHexagon)
open ThetaFamily.Symmetry.ClosedDoubleFamily (closedDoubleFamily)
open HyperbolicPants.Gluing (cuffIndex)
open MatchedPants (Slits)
open Uncrossing (matchingCost)
open DevelopedFoldCosts (seamLength bounds_of_developed_folds)
open scoped BigOperators

/-- Center the representative of the twist before dividing it by two. -/
theorem exists_signed_half_twists (l : Lengths) (t : Triple) :
    ∃ r : Triple, (∀ i, ((2 * r i : ℝ) : AddCircle (period (thetaHexagon l) i)) =
        (t i : AddCircle (period (thetaHexagon l) i))) ∧
      ∀ i, |r i| ≤ (thetaHexagon l).length (cuffIndex i) / 2 := by
  let H := thetaHexagon l
  let a (i : Fin 3) := H.length (cuffIndex i)
  let q (i : Fin 3) : Set.Ico (-a i) (-a i + period H i) :=
    letI : Fact (0 < period H i) := ⟨period_pos H i⟩
    AddCircle.equivIco (period H i) (-a i) (t i : AddCircle (period H i))
  refine ⟨fun i => (q i).val / 2, ?_, ?_⟩
  · intro i
    have he : 2 * ((q i).val / 2) = (q i).val := by ring
    rw [he]
    letI : Fact (0 < period H i) := ⟨period_pos H i⟩
    exact AddCircle.coe_equivIco
  · intro i
    obtain ⟨hlo, hhi⟩ := (q i).property
    change (q i).val < -a i + 2 * a i at hhi
    change |(q i).val / 2| ≤ a i / 2
    exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- The cost inequalities use precisely the markings, trace and distances
from the shortest marked double. -/
theorem exists_bounds_of_marked_double {X : GenusTwo} {h : Hyperelliptic X}
    {l : Lengths} {t : Triple} {ends : Fin 3 × Fin 2 ≃ ↥(fixedPoints h)}
    (slits : Slits h ends) (hmin : ∀ other, matchingCost h ends ≤ matchingCost h other)
    (E : @IsometryEquiv X.val.carrier (closedDoubleFamily l t).val.carrier
      (intrinsicPseudoMetric X.val) (intrinsicPseudoMetric (closedDoubleFamily l t).val))
    (Q : Space h ≃ₜ Space (thetaHyperelliptic l t))
    (hConj : ∀ x, E (h.ι x) = (thetaHyperelliptic l t).ι (E x))
    (hSquare : ∀ x, Q (project h x) = project (thetaHyperelliptic l t) (E x))
    (hTrace : ∀ i, Q '' range (slits i).path =
      project (thetaHyperelliptic l t) '' range (closedDoubleCuff l t i).path)
    (hlen : ∀ i, (slits i).length = dist (project h (ends (i, 0)).val)
        (project h (ends (i, 1)).val)) :
    ∃ r : Triple, (∀ i, ((2 * r i : ℝ) : AddCircle (period (thetaHexagon l) i)) =
        (t i : AddCircle (period (thetaHexagon l) i))) ∧
      (∀ i, |r i| ≤ (thetaHexagon l).length (cuffIndex i) / 2) ∧
      (∀ i : Fin 3,
        ((slits i).length + (slits (i + 1)).length ≤
          seamLength l r i false true + seamLength l r i true false) ∧
        ((slits i).length + (slits (i + 1)).length ≤
          seamLength l r i false false + seamLength l r i true true)) ∧
      (∑ i : Fin 3, (slits i).length) ≤ ∑ i : Fin 3, seamLength l r i false false := by
  obtain ⟨D⟩ := FirstPantLiftTransport.nonempty_of_marked_double h l t E Q hSquare
  obtain ⟨r, hr, hcap⟩ := exists_signed_half_twists l t
  let g := @IsometryEquiv.toEquiv X.val.carrier (closedDoubleFamily l t).val.carrier
    (intrinsicPseudoMetric X.val) (intrinsicPseudoMetric (closedDoubleFamily l t).val) E
  exact ⟨r, hr, hcap, bounds_of_developed_folds slits hmin g Q D
    hConj hSquare hTrace r hr hcap hlen⟩

end Bolza.PaperSkeleton.ShortestMatching.MarkedFoldCosts

#print axioms Bolza.PaperSkeleton.ShortestMatching.MarkedFoldCosts.exists_signed_half_twists
#print axioms Bolza.PaperSkeleton.ShortestMatching.MarkedFoldCosts.exists_bounds_of_marked_double
