/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.ShortestMatching.AC0070PhysicalChordMirror
import Bolza.PaperSkeleton.ShortestMatching.AC0070PhysicalChordSeparator

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Bolza.PaperSkeleton.ShortestMatching.AC0070PhysicalChordBothBanks

open Set Model Theta
open BersDraft.Hyperelliptic BersDraft.HyperellipticQuotientBasic
open BersDraft.HyperellipticQuotientThetaSwapModel (thetaHyperelliptic)
open HyperbolicPolygons.Hexagon HyperbolicPants.Gluing
open ThetaFamily.CuffCircle (period)
open ThetaFamily.DoubleDecomposition.CuffCurve (closedDoubleCuff)
open ThetaFamily.OrbitSurface.ConcreteAtlas (thetaHexagon)
open ThetaFamily.Symmetry.ClosedDoubleFamily (closedDoubleFamily)
open MatchedPants (Slits slitLengths)
open AC0070PhysicalChordClearance (StrictSpokeScore)
open AC0070PhysicalChordSeamInput (SeamCrossing ArclengthLine)

/-- Compose the physical marking with a labelled model marking. The
same original slit range maps to the same cuff label in the new model. -/
theorem compose_marked_double {X : GenusTwo} {h : Hyperelliptic X} {l : Lengths}
    {t u : Triple} {ends : Fin 3 × Fin 2 ≃ ↥(fixedPoints h)} (slits : Slits h ends)
    (E : @IsometryEquiv X.val.carrier (closedDoubleFamily l t).val.carrier
      (intrinsicPseudoMetric X.val) (intrinsicPseudoMetric (closedDoubleFamily l t).val))
    (Q : Space h ≃ₜ Space (thetaHyperelliptic l t))
    (hConj : ∀ x, E (h.ι x) = (thetaHyperelliptic l t).ι (E x))
    (hSquare : ∀ x, Q (project h x) = project (thetaHyperelliptic l t) (E x))
    (hTrace : ∀ j, Q '' range (slits j).path =
      project (thetaHyperelliptic l t) '' range (closedDoubleCuff l t j).path)
    (E' : @IsometryEquiv (closedDoubleFamily l t).val.carrier (closedDoubleFamily l u).val.carrier
      (intrinsicPseudoMetric (closedDoubleFamily l t).val)
      (intrinsicPseudoMetric (closedDoubleFamily l u).val))
    (Q' : Space (thetaHyperelliptic l t) ≃ₜ Space (thetaHyperelliptic l u))
    (hConj' : ∀ x, E' ((thetaHyperelliptic l t).ι x) = (thetaHyperelliptic l u).ι (E' x))
    (hSquare' : ∀ x, Q' (project (thetaHyperelliptic l t) x) = project (thetaHyperelliptic l u) (E' x))
    (hTrace' : ∀ j, Q' '' (project (thetaHyperelliptic l t) '' range (closedDoubleCuff l t j).path) =
      project (thetaHyperelliptic l u) '' range (closedDoubleCuff l u j).path) :
    ∃ (D : @IsometryEquiv X.val.carrier (closedDoubleFamily l u).val.carrier
      (intrinsicPseudoMetric X.val) (intrinsicPseudoMetric (closedDoubleFamily l u).val))
      (P : Space h ≃ₜ Space (thetaHyperelliptic l u)),
      (∀ x, D (h.ι x) = (thetaHyperelliptic l u).ι (D x)) ∧
      (∀ x, P (project h x) = project (thetaHyperelliptic l u) (D x)) ∧
      ∀ j, P '' range (slits j).path =
        project (thetaHyperelliptic l u) '' range (closedDoubleCuff l u j).path := by
  let D := @IsometryEquiv.trans _ _ _ (intrinsicPseudoMetric X.val)
    (intrinsicPseudoMetric (closedDoubleFamily l t).val)
    (intrinsicPseudoMetric (closedDoubleFamily l u).val) E E'
  refine ⟨D, Q.trans Q', ?_, ?_, ?_⟩
  · intro x
    change E' (E (h.ι x)) = (thetaHyperelliptic l u).ι (E' (E x))
    rw [hConj, hConj']
  · intro x
    change Q' (Q (project h x)) = project (thetaHyperelliptic l u) (E' (E x))
    rw [hSquare, hSquare']
  · intro j
    change (fun x => Q' (Q x)) '' range (slits j).path = _
    calc
      _ = Q' '' (Q '' range (slits j).path) :=
        (image_image (⇑Q') (⇑Q) (range (slits j).path)).symm
      _ = _ := (congrArg (Set.image (⇑Q')) (hTrace j)).trans (hTrace' j)

/-- The mirrored marking turns the second-hexagon case into the first
with the same native slits. The separator inequality is even in the
chosen outgoing offset. -/
theorem separating_test_both_banks_of_upstream {X : GenusTwo} {h : Hyperelliptic X}
    {t : Triple} {ends : Fin 3 × Fin 2 ≃ ↥(fixedPoints h)}
    (S : StrictSpokeScore) (crossing : SeamCrossing) (arclength : ArclengthLine)
    (slits : Slits h ends)
    (E : @IsometryEquiv X.val.carrier (closedDoubleFamily (slitLengths slits) t).val.carrier
      (intrinsicPseudoMetric X.val) (intrinsicPseudoMetric (closedDoubleFamily (slitLengths slits) t).val))
    (Q : Space h ≃ₜ Space (thetaHyperelliptic (slitLengths slits) t))
    (hConj : ∀ x, E (h.ι x) = (thetaHyperelliptic (slitLengths slits) t).ι (E x))
    (hSquare : ∀ x, Q (project h x) = project (thetaHyperelliptic (slitLengths slits) t) (E x))
    (hTrace : ∀ j, Q '' range (slits j).path =
      project (thetaHyperelliptic (slitLengths slits) t) ''
        range (closedDoubleCuff (slitLengths slits) t j).path)
    (hlevel : KYGlobal.ShortestMatching.level ≤ lambda1 X.val)
    (i : Fin 3) (x y : ℝ)
    (ht₀ : ((2 * x : ℝ) : AddCircle (period (thetaHexagon (slitLengths slits)) i)) =
      (t i : AddCircle (period (thetaHexagon (slitLengths slits)) i)))
    (ht₁ : ((2 * y : ℝ) : AddCircle (period (thetaHexagon (slitLengths slits)) (i + 1))) =
      (t (i + 1) : AddCircle (period (thetaHexagon (slitLengths slits)) (i + 1)))) :
    let H := thetaHexagon (slitLengths slits)
    let ai := H.length (cuffIndex i)
    let aj := H.length (cuffIndex (i + 1))
    let ak := H.length (cuffIndex (i + 2))
    |x| ≤ ai / 2 → |y| ≤ aj / 2 →
    Real.cosh ((7537 / 1000 : ℝ) / 4) ^ 2 * Real.sinh ai ^ 2 <
      KYGlobal.FoldWord.disc (Real.cosh ai) (Real.cosh aj) (Real.cosh ak) * Real.cosh x ^ 2 := by
  dsimp only
  intro hxcap hycap
  by_cases hx : x ≤ 0
  · exact AC0070PhysicalChordSeparator.separating_test_first_bank_of_upstream
      S crossing arclength slits E Q hConj hSquare hTrace hlevel i x y hx ht₀ ht₁ hxcap hycap
  · let l := slitLengths slits
    let H := thetaHexagon l
    let u : Triple := fun j => -t j
    obtain ⟨E', Q', hConj', hSquare', hTrace'⟩ :=
      AC0070PhysicalChordMirror.exists_reflected_marked_double l t
    obtain ⟨D, P, hD, hP, hPTrace⟩ := compose_marked_double slits E Q hConj hSquare hTrace
      E' Q' hConj' hSquare' hTrace'
    have hneg (j : Fin 3) (a : ℝ)
        (ha : ((2 * a : ℝ) : AddCircle (period H j)) = (t j : AddCircle (period H j))) :
        ((2 * -a : ℝ) : AddCircle (period H j)) = (u j : AddCircle (period H j)) := by
      change ((2 * -a : ℝ) : AddCircle (period H j)) = ((-t j : ℝ) : AddCircle (period H j))
      rw [mul_neg, AddCircle.coe_neg, AddCircle.coe_neg, ha]
    have htest := AC0070PhysicalChordSeparator.separating_test_first_bank_of_upstream
      S crossing arclength slits D P hD hP hPTrace hlevel i (-x) (-y)
      (neg_nonpos.mpr (le_of_not_ge hx)) (hneg i x ht₀) (hneg (i + 1) y ht₁)
      (by simpa only [abs_neg] using hxcap) (by simpa only [abs_neg] using hycap)
    simpa only [Real.cosh_neg] using htest

end Bolza.PaperSkeleton.ShortestMatching.AC0070PhysicalChordBothBanks
