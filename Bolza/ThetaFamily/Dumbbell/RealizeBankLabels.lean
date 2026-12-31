/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.ThetaFamily.Dumbbell.RealizeBankCollision
import Bolza.ThetaFamily.Dumbbell.RealizeEndAddress
import Bolza.ThetaFamily.Symmetry.HexagonRelabel
import Mathlib.Tactic.FinCases

noncomputable section
set_option autoImplicit false

namespace Bolza.ThetaFamily.Dumbbell.RealizeBankLabels

open Set PaperSkeleton.Model PaperSkeleton.Theta
open PaperSkeleton.BersDraft.Incidence (tag tag_iff)
open PaperSkeleton.MetricPants.ActualCollars
open PaperSkeleton.MetricPants.ActualCutInputs
open PaperSkeleton.MetricPants.CutArcLift
open PaperSkeleton.MetricPants.SeamComplementCover (BaseCut)
open HyperbolicPants.Gluing
open ThetaFamily.CuffCircle ThetaFamily.Symmetry.HexagonRelabel
open ThetaFamily.Dumbbell.Cuffs ThetaFamily.Dumbbell.RealizeCoverage
open ThetaFamily.Dumbbell.RealizeBankCollision ThetaFamily.Dumbbell.RealizeEndAddress

variable {X : GenusTwo} {l : Lengths} {D : PantsDecomposition X l}
variable {B : Bool ≃ Bool} (I : ∀ b, CutInputs D (B b)) (r : Bool → Fin 3)

/-- The actual signed bank of the model cuff (j) on side (b). -/
def bank (b : Bool) (j : Fin 3) : Adjacent (I b).A (B b) :=
  (I b).q (cuffLabel (r b) false j)

theorem end_label (i : Fin 3) (e : Bool) :
    pantsLengthIndex (endSide i e) (endCuff i e) = i := by
  fin_cases i <;> cases e <;> decide +kernel

private theorem bank_injective (A : Collars D) (hA : ∀ b, (I b).A = A) :
    Function.Injective (fun p : Bool × Fin 3 => (bank I r p.1 p.2).val) := by
  have htag (b : Bool) (j : Fin 3) : tag A (bank I r b j).val = B b := by
    rw [← hA b]
    exact (tag_iff _ _ _).mpr (bank I r b j).property
  rintro ⟨b, j⟩ ⟨c, k⟩ h
  have hb : b = c := B.injective ((htag b j).symm.trans
    ((congrArg (tag A) h).trans (htag c k)))
  subst c
  have hh := (I b).q.injective (show bank I r b j = bank I r b k from Subtype.ext h)
  exact Prod.ext rfl (add_left_cancel (show r b + j = r b + k from hh))

private theorem actual_end_injective (A : Collars D) (hA : ∀ b, (I b).A = A)
    (hl : ∀ b j, (bank I r b j).val.1 = pantsLengthIndex b j) (i : Fin 3) :
    Function.Injective (fun e => (bank I r (endSide i e) (endCuff i e)).val.2) := by
  intro e f hs
  let p : Bool × Fin 3 := (endSide i e, endCuff i e)
  let q : Bool × Fin 3 := (endSide i f, endCuff i f)
  have hp : (bank I r p.1 p.2).val.1 = i :=
    (hl (endSide i e) (endCuff i e)).trans (end_label i e)
  have hq : (bank I r q.1 q.2).val.1 = i :=
    (hl (endSide i f) (endCuff i f)).trans (end_label i f)
  have heq : (bank I r p.1 p.2).val = (bank I r q.1 q.2).val :=
    Prod.ext (hp.trans hq.symm) hs
  have hb : p = q := bank_injective I r A hA heq
  exact (address_of_end i e).symm.trans
    ((congrArg (fun v : Bool × Fin 3 => endBit v.1 v.2) hb).trans (address_of_end i f))

/-- Read the actual signs in model end order. -/
def actualSigns (A : Collars D) (hA : ∀ b, (I b).A = A)
    (hl : ∀ b j, (bank I r b j).val.1 = pantsLengthIndex b j) (i : Fin 3) : Bool ≃ Bool := by
  let f : Bool → Bool := fun e => (bank I r (endSide i e) (endCuff i e)).val.2
  have hf : Function.Injective f := actual_end_injective I r A hA hl i
  exact Equiv.ofBijective f ⟨hf, Finite.injective_iff_surjective.mp hf⟩

private theorem mem_model_cuff
    {b : Bool} {p : Pants (hexagon l b)} {j : Fin 3}
    (F : Pants (hexagon l b) ≃ₜ BaseCut D (B b) (I b).z)
    (hF : F '' range (cuffParam (hexagon l b) j) = signedBoundary (I b).hz (bank I r b j))
    (hp : F p ∈ signedBoundary (I b).hz (bank I r b j)) :
    ∃ v : AddCircle (period (hexagon l b) j), cuffParam (hexagon l b) j v = p := by
  rw [← hF] at hp
  obtain ⟨_, ⟨v, rfl⟩, hv⟩ := hp
  exact ⟨v, F.injective hv⟩

private theorem model_bit_of_bank (A : Collars D) (hA : ∀ b, (I b).A = A)
    (hl : ∀ b j, (bank I r b j).val.1 = pantsLengthIndex b j)
    (b : Bool) (j : Fin 3) (q : Adjacent (I b).A (B b)) (hbq : bank I r b j = q) :
    (actualSigns I r A hA hl (pantsLengthIndex b j)).symm q.val.2 = endBit b j := by
  let E := actualSigns I r A hA hl (pantsLengthIndex b j)
  have h : E (endBit b j) = (bank I r b j).val.2 :=
    congrArg (fun p : Bool × Fin 3 => (bank I r p.1 p.2).val.2) (end_of_address b j)
  rw [hbq] at h
  exact (congrArg E.symm h.symm).trans (E.symm_apply_apply _)

theorem bank_incidence (A : Collars D) (hA : ∀ b, (I b).A = A)
    (hl : ∀ b j, (bank I r b j).val.1 = pantsLengthIndex b j)
    (F : ∀ b, Pants (hexagon l b) ≃ₜ BaseCut D (B b) (I b).z)
    (hF : ∀ b j, F b '' range (cuffParam (hexagon l b) j) =
      signedBoundary (I b).hz (bank I r b j)) :
    ∀ (b : Bool) (p : Pants (hexagon l b)) (q : Adjacent (I b).A (B b))
      (i : Fin 3), q.val.1 = i → F b p ∈ signedBoundary (I b).hz q →
      ∃ s : AddCircle (l.val i),
        (⟨b, p⟩ : Representatives l) = endPoint l 0 i ((actualSigns I r A hA hl i).symm q.val.2) s := by
  intro b p q i hi hp
  let j := (I b).q.symm q - r b
  have hbq : bank I r b j = q := by
    change (I b).q (r b + ((I b).q.symm q - r b)) = q
    rw [add_comm, sub_add_cancel, Equiv.apply_symm_apply]
  have hij : pantsLengthIndex b j = i := (hl b j).symm.trans
    ((congrArg (fun k : Adjacent (I b).A (B b) => k.val.1) hbq).trans hi)
  clear hi
  subst i
  have hp' : F b p ∈ signedBoundary (I b).hz (bank I r b j) := by rwa [hbq]
  obtain ⟨v, hv⟩ := mem_model_cuff I r (F b) (hF b j) hp'
  obtain ⟨s, hs⟩ := local_cuff_has_end b j v
  refine ⟨s, ?_⟩
  rw [model_bit_of_bank I r A hA hl b j q hbq]
  exact (congrArg (Sigma.mk b) hv.symm).trans hs.symm

theorem projectPants_collision (A : Collars D) (hA : ∀ b, (I b).A = A)
    (hl : ∀ b j, (bank I r b j).val.1 = pantsLengthIndex b j)
    (F : ∀ b, Pants (hexagon l b) ≃ₜ BaseCut D (B b) (I b).z)
    (hF : ∀ b j, F b '' range (cuffParam (hexagon l b) j) =
      signedBoundary (I b).hz (bank I r b j)) :
    ∀ x y, projectPants B I F x = projectPants B I F y → x = y ∨
      ∃ (i : Fin 3) (e : Bool) (s u : AddCircle (l.val i)),
        x = endPoint l 0 i e s ∧ y = endPoint l 0 i (!e) u :=
  projectPants_collision_of_banks A B I hA F
    (fun i => (actualSigns I r A hA hl i).symm) (bank_incidence I r A hA hl F hF)

end Bolza.ThetaFamily.Dumbbell.RealizeBankLabels
