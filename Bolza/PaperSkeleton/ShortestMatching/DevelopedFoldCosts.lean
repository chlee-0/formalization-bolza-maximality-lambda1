/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.ShortestMatching.SeamPathDistance
import Bolza.PaperSkeleton.ShortestMatching.Uncrossing

/-! The alternative costs of a shortest matching in the developed first
pant of the same quotient. The marking square and development are the
ones used by the native fold-distance calculation. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.ShortestMatching.DevelopedFoldCosts

open Set Model Theta
open BersDraft.Hyperelliptic BersDraft.HyperellipticQuotientBasic
open BersDraft.HyperellipticQuotientMetric
open BersDraft.HyperellipticQuotientThetaSwapModel (thetaHyperelliptic)
open HyperbolicPants.Gluing (cuffIndex)
open ThetaFamily.CuffCircle (period)
open ThetaFamily.DoubleDecomposition.CuffCurve (closedDoubleCuff)
open ThetaFamily.OrbitSurface.ConcreteAtlas (thetaHexagon)
open ThetaFamily.Symmetry.ClosedDoubleFamily (closedDoubleFamily)
open MatchedPants (Slits)
open SeamPathDistance
open Uncrossing (matchingCost fold_cost_bounds)
open scoped BigOperators

variable {X : GenusTwo} {h : Hyperelliptic X} {l : Lengths} {t : Triple}

/-- The length of the developed path from cuff i to cuff i + 1 with
the prescribed two endpoint choices. -/
def seamLength (l : Lengths) (r : Triple) (i : Fin 3) (e f : Bool) : ℝ :=
  let H := thetaHexagon l
  Real.arcosh (developedCosh H i
    (offset (H.length (cuffIndex i)) (r i) e)
    (offset (H.length (cuffIndex (i + 1))) (r (i + 1)) f))

/-- A minimizing slit matching bounds both competing pairings across
each seam and the three-path matching along the cyclic seams. The
two options are ordered as in the KY lemma on minimal cuffs. -/
theorem bounds_of_developed_folds
    {ends : Fin 3 × Fin 2 ≃ ↥(fixedPoints h)} (slits : Slits h ends)
    (hmin : ∀ other, matchingCost h ends ≤ matchingCost h other)
    (g : X.val.carrier ≃ (closedDoubleFamily l t).val.carrier)
    (Q : Space h ≃ₜ Space (thetaHyperelliptic l t)) (D : FirstPantLifts Q)
    (hConj : ∀ x, g (h.ι x) = (thetaHyperelliptic l t).ι (g x))
    (hSquare : ∀ x, Q (project h x) = project (thetaHyperelliptic l t) (g x))
    (hTrace : ∀ i, Q '' range (slits i).path =
      project (thetaHyperelliptic l t) '' range (closedDoubleCuff l t i).path)
    (r : Triple) (ht : ∀ i,
      ((2 * r i : ℝ) : AddCircle (period (thetaHexagon l) i)) =
        (t i : AddCircle (period (thetaHexagon l) i)))
    (hr : ∀ i, |r i| ≤ (thetaHexagon l).length (cuffIndex i) / 2)
    (hlen : ∀ i, (slits i).length = dist (project h (ends (i, 0)).val)
        (project h (ends (i, 1)).val)) :
    (∀ i : Fin 3,
      ((slits i).length + (slits (i + 1)).length ≤
        seamLength l r i false true + seamLength l r i true false) ∧
      ((slits i).length + (slits (i + 1)).length ≤
        seamLength l r i false false + seamLength l r i true true)) ∧
    (∑ i : Fin 3, (slits i).length) ≤ ∑ i : Fin 3, seamLength l r i false false := by
  let near (i : Fin 3) := physicalFold Q i (r i) true false
  let far (i : Fin 3) := physicalFold Q i (r i) true true
  have hin (i : Fin 3) :
      physicalFold Q i (r i) false false = far i ∧
        physicalFold Q i (r i) false true = near i ∧ far i ≠ near i :=
    physicalFold_switch Q i (r i) (ht i)
  have hlabels (i : Fin 3) :
      (near i = project h (ends (i, 0)).val ∧ far i = project h (ends (i, 1)).val) ∨
      (near i = project h (ends (i, 1)).val ∧ far i = project h (ends (i, 0)).val) := by
    have hn : near i = project h (ends (i, 0)).val ∨
        near i = project h (ends (i, 1)).val :=
      physicalFold_is_endpoint slits g Q hConj hSquare i (hTrace i) (r i) (ht i) true false
    have hf : far i = project h (ends (i, 0)).val ∨
        far i = project h (ends (i, 1)).val :=
      physicalFold_is_endpoint slits g Q hConj hSquare i (hTrace i) (r i) (ht i) true true
    rcases hn with hn | hn <;> rcases hf with hf | hf
    · exact False.elim ((hin i).2.2 (hf.trans hn.symm))
    · exact Or.inl ⟨hn, hf⟩
    · exact Or.inr ⟨hn, hf⟩
    · exact False.elim ((hin i).2.2 (hf.trans hn.symm))
  have hlength (i : Fin 3) : (slits i).length = dist (near i) (far i) := by
    rcases hlabels i with ⟨hn, hf⟩ | ⟨hn, hf⟩
    · rw [hn, hf, hlen]
    · rw [hn, hf, dist_comm, hlen]
  obtain ⟨hpairs, hcycle⟩ := fold_cost_bounds h ends hmin near far hlabels
  have hseam (i : Fin 3) (e f : Bool) :
      dist (physicalFold Q i (r i) true e) (physicalFold Q (i + 1) (r (i + 1)) false f) ≤
        seamLength l r i e f :=
    physicalFold_dist_le Q D r i e f (hr i) (hr (i + 1))
  constructor
  · intro i
    have hne : i ≠ i + 1 := by
      intro hi
      have h01 : (0 : Fin 3) = 1 :=
        add_left_cancel ((add_zero i).trans hi)
      exact (by decide : (0 : Fin 3) ≠ 1) h01
    obtain ⟨hcrossed, hparallel⟩ := hpairs i (i + 1) hne
    rw [hlength i, hlength (i + 1)]
    constructor
    · apply hparallel.trans
      exact add_le_add
        (by simpa only [near, (hin (i + 1)).2.1] using hseam i false true)
        (by simpa only [far, (hin (i + 1)).1] using hseam i true false)
    · apply hcrossed.trans
      exact add_le_add
        (by simpa only [near, (hin (i + 1)).1] using hseam i false false)
        (by simpa only [near, far, (hin (i + 1)).2.1, dist_comm] using hseam i true true)
  · have hsum : (∑ i : Fin 3, (slits i).length) = matchingCost h ends := by
      simp only [matchingCost, hlen]
    rw [hsum]
    exact hcycle.trans (Finset.sum_le_sum fun i _ =>
      by simpa only [near, (hin (i + 1)).1] using hseam i false false)

end Bolza.PaperSkeleton.ShortestMatching.DevelopedFoldCosts

#print axioms Bolza.PaperSkeleton.ShortestMatching.DevelopedFoldCosts.bounds_of_developed_folds
