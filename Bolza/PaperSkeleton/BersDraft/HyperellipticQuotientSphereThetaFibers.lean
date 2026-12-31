/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientSpherePieces
import Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientSphereCuffFold
public import Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientThetaSwapModel
public import Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientOpen

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientSphereThetaFibers

open Set
open PaperSkeleton.Theta (Lengths Triple)
open HyperbolicPolygons.Hexagon HyperbolicPants.Gluing
open ThetaFamily.Double ThetaFamily.DoubleSwap ThetaFamily.DoubleAtlasBall
open ThetaFamily.CuffCircle ThetaFamily.Symmetry.PantsCongruence
open ThetaFamily.OrbitSurface.ConcreteAtlas ThetaFamily.OrbitSurface.ClosedDouble
open ThetaFamily.Symmetry.ClosedDoubleFamily (closedDoubleFamily)
open HyperellipticQuotientBasic HyperellipticQuotientOpen
open HyperellipticQuotientThetaSwapModel HyperellipticQuotientSpherePieces
open HyperellipticQuotientSphereCuffFold

/-- The existing atlas map with its source typed as the model's native carrier. -/
def modelHomeomorph (l : Lengths) (t : Triple) :
    (closedDoubleFamily l t).val.carrier ≃ₜ Double (thetaHexagon l) t :=
  closedDoubleHomeomorph l t

/-- Project the first pant, retaining its native cuff coordinates. -/
def pantMap (l : Lengths) (t : Triple) (p : Pants (thetaHexagon l)) :
    Space (thetaHyperelliptic l t) :=
  project (thetaHyperelliptic l t) ((modelHomeomorph l t).symm
    (incl (thetaHexagon l) t false p))

private theorem swap_preimage (l : Lengths) (t : Triple) (z : Double (thetaHexagon l) t) :
    (thetaHyperelliptic l t).ι ((modelHomeomorph l t).symm z) =
      (modelHomeomorph l t).symm (swap (thetaHexagon l) t z) := by
  let E := closedDoubleHomeomorph l t
  have he : thetaSwap l t (E.symm z) = E.symm (swap (thetaHexagon l) t z) := by
    apply E.injective
    calc
      E (thetaSwap l t (E.symm z)) = swap (thetaHexagon l) t (E (E.symm z)) :=
        thetaSwap_conj l t (E.symm z)
      _ = swap (thetaHexagon l) t z := congrArg _ (E.apply_symm_apply z)
      _ = E (E.symm (swap (thetaHexagon l) t z)) := (E.apply_symm_apply _).symm
  exact (thetaHyperelliptic_apply l t (E.symm z)).trans he

theorem pantMap_surjective (l : Lengths) (t : Triple) : Function.Surjective (pantMap l t) := by
  intro x
  obtain ⟨p, rfl⟩ := project_surjective (thetaHyperelliptic l t) x
  let E := modelHomeomorph l t
  obtain ⟨⟨a, q⟩, hq⟩ := (proj_quotient (thetaHexagon l) t).surjective (E p)
  change incl (thetaHexagon l) t a q = E p at hq
  refine ⟨q, (project_eq (thetaHyperelliptic l t) _ _).mpr ?_⟩
  cases a
  · exact Or.inl ((E.symm_apply_apply p).symm.trans (congrArg E.symm hq.symm))
  · refine Or.inr ?_
    calc
      p = E.symm (incl (thetaHexagon l) t true q) :=
        (E.symm_apply_apply p).symm.trans (congrArg E.symm hq.symm)
      _ = E.symm (swap (thetaHexagon l) t (incl (thetaHexagon l) t false q)) :=
        congrArg E.symm (swap_incl (thetaHexagon l) t false q).symm
      _ = (thetaHyperelliptic l t).ι (E.symm (incl (thetaHexagon l) t false q)) :=
        (swap_preimage l t (incl (thetaHexagon l) t false q)).symm

theorem pantMap_eq_iff (l : Lengths) (t : Triple) (p q : Pants (thetaHexagon l)) :
    pantMap l t p = pantMap l t q ↔ p = q ∨ Cross (thetaHexagon l) t p q := by
  unfold pantMap
  rw [project_eq, swap_preimage, swap_incl, Bool.not_false]
  simp only [(modelHomeomorph l t).symm.injective.eq_iff]
  let H := thetaHexagon l
  constructor
  · rintro (h | h)
    · rcases (incl_eq_iff H t false false p q).mp h.symm with he | hn
      · exact Or.inl he.2
      · exact (hn.1 rfl).elim
    · rcases (incl_eq_iff H t true false p q).mp h.symm with he | hn
      · cases he.1
      · exact Or.inr hn.2
  · rintro (rfl | h)
    · exact Or.inl rfl
    · exact Or.inr ((incl_eq_iff H t true false p q).mpr (Or.inr ⟨Ne.symm Bool.false_ne_true, h⟩)).symm

theorem pantMap_continuous (l : Lengths) (t : Triple) : Continuous (pantMap l t) :=
  (project_continuous (thetaHyperelliptic l t)).comp ((modelHomeomorph l t).symm.continuous.comp
    ((proj_quotient (thetaHexagon l) t).continuous.comp (continuous_const.prodMk continuous_id)))

private theorem cross_zero_iff (H : RightAngledHexagon) (p q : Pants H) :
    Cross H (fun _ => 0) p q ↔
      ∃ i : Fin 3, p ∈ range (cuffParam H i) ∧ q = seamReflection H p := by
  constructor
  · rintro ⟨i, s, rfl, rfl⟩
    exact ⟨i, mem_range_self s, zero_fold_on_cuffParam H i s⟩
  · rintro ⟨i, ⟨s, rfl⟩, rfl⟩
    exact ⟨i, s, rfl, (zero_fold_on_cuffParam H i s).symm⟩

/-- At zero twist the two representative hexagons have no self-identifications.
Their different-sheet fibers match exactly the labelled boundary. -/
theorem zero_piece_eq_iff (l : Lengths) (a b : Bool) (p q : Piece (thetaHexagon l)) :
    pantMap l (fun _ => 0) (pieceInclusion (thetaHexagon l) a p) =
      pantMap l (fun _ => 0) (pieceInclusion (thetaHexagon l) b q) ↔
        p = q ∧ (a = b ∨ Boundary (thetaHexagon l) p) := by
  let H := thetaHexagon l
  rw [pantMap_eq_iff, cross_zero_iff, piece_eq_iff, boundary_iff]
  constructor
  · rintro (⟨rfl, hab | hs⟩ | ⟨i, hi, he⟩)
    · exact ⟨rfl, Or.inl hab⟩
    · exact ⟨rfl, Or.inr (Or.inl hs)⟩
    · rw [seamReflection_incl] at he
      have hpq := (piece_eq_iff H b (!a) q p).mp he
      exact ⟨hpq.1.symm, Or.inr (Or.inr ⟨i, (piece_mem_cuff_iff H a p i).mp hi⟩)⟩
  · rintro ⟨rfl, hab | hs | ⟨i, hi⟩⟩
    · exact Or.inl ⟨rfl, Or.inl hab⟩
    · exact Or.inl ⟨rfl, Or.inr hs⟩
    · by_cases h : a = b
      · exact Or.inl ⟨rfl, Or.inl h⟩
      · have hb : b = !a := by cases a <;> cases b <;> first | rfl | exact (h rfl).elim
        exact Or.inr ⟨i, (piece_mem_cuff_iff H a p i).mpr hi, by
          rw [seamReflection_incl, hb]⟩

end Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientSphereThetaFibers
