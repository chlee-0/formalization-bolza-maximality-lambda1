/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.MetricPants.ActualCutInputs
public import Bolza.PaperSkeleton.MetricPants.ActualSideClosureBoundary
public import Bolza.PaperSkeleton.MetricPants.SeamComplementCover
import Bolza.PaperSkeleton.BersDraft.Incidence

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.ThetaFamily.Dumbbell.RealizeCutCollision

open Set Topology PaperSkeleton.Model PaperSkeleton.Theta
open PaperSkeleton.BersDraft.Incidence (tag tag_iff)
open PaperSkeleton.MetricPants.ActualCollars
open PaperSkeleton.MetricPants.ActualCutInputs
open PaperSkeleton.MetricPants.ActualSideClosureBoundary
open PaperSkeleton.MetricPants.CutArcLift
open PaperSkeleton.MetricPants.CutSideHomeomorph
open PaperSkeleton.MetricPants.LiftedSides (piece)
open PaperSkeleton.MetricPants.SeamComplementCover (BaseCut)

variable {X : GenusTwo} {l : Lengths} {D : PantsDecomposition X l}

private theorem projection_cases {b : Bool} (I : CutInputs D b) (p : BaseCut D b I.z) :
    forgetCut X.val (piece X.val (D.side b) I.z) p ∈ D.side b ∨
      ∃ q : Adjacent I.A b, p ∈ signedBoundary I.hz q := by
  by_cases hp : p ∈ cutInterior X.val (piece X.val (D.side b) I.z)
  · exact Or.inl ((forget_mem_side_iff I.T p).mpr hp)
  · exact Or.inr (exists_mem_signedBoundary (A := I.A) I.hz hp)

private theorem open_side_no_cuff {x : X.val.carrier} {b : Bool} {i : Fin 3}
    (hx : x ∈ D.side b) (hi : x ∈ range (D.curves i).path) : False := by
  have hu : x ∈ D.side false ∪ D.side true := by
    cases b
    · exact Or.inl hx
    · exact Or.inr hx
  rw [D.complement] at hu
  exact hu (mem_iUnion.mpr ⟨i, hi⟩)

private theorem same_side {x : X.val.carrier} {b c : Bool}
    (hb : x ∈ D.side b) (hc : x ∈ D.side c) : b = c := by
  cases b <;> cases c
  · rfl
  · exact (disjoint_left.mp D.sides_disjoint hb hc).elim
  · exact (disjoint_left.mp D.sides_disjoint hc hb).elim
  · rfl

private theorem bank_tag (A : Collars D) {b : Bool} (I : CutInputs D b)
    (hA : I.A = A) (q : Adjacent I.A b) : tag A q.val = b := by
  rw [← hA]
  exact (tag_iff I.A q.val b).mpr q.property

/-- Projection identifies distinct points of the two signed cuts only
between the opposite banks of one ambient cuff. The conclusion includes
two distinct banks within the same cut. -/
theorem forgetCut_collision (A : Collars D) (B : Bool ≃ Bool)
    (I : ∀ b, CutInputs D (B b)) (hA : ∀ b, (I b).A = A)
    {b c : Bool} (p : BaseCut D (B b) (I b).z) (r : BaseCut D (B c) (I c).z)
    (h : forgetCut X.val (piece X.val (D.side (B b)) (I b).z) p =
      forgetCut X.val (piece X.val (D.side (B c)) (I c).z) r) :
    (b = c ∧ HEq p r) ∨
      ∃ (q : Adjacent (I b).A (B b)) (q' : Adjacent (I c).A (B c)),
        p ∈ signedBoundary (I b).hz q ∧ r ∈ signedBoundary (I c).hz q' ∧
        q.val.1 = q'.val.1 ∧ q.val.2 ≠ q'.val.2 := by
  rcases projection_cases (I b) p with hp | ⟨q, hq⟩
  · rcases projection_cases (I c) r with hr | ⟨q', hq'⟩
    · have hbc := B.injective (same_side hp (h.symm ▸ hr))
      subst c
      have hpi := (forget_mem_side_iff (I b).T p).mp hp
      have hri := (forget_mem_side_iff (I b).T r).mp hr
      have hv : sideView X.val (S := D.side (B b)) (z := (I b).z) ⟨p, hpi⟩ =
          sideView X.val (S := D.side (B b)) (z := (I b).z) ⟨r, hri⟩ := Subtype.ext h
      have he := sideView_injective X.val hv
      exact Or.inl ⟨rfl, heq_of_eq (congrArg Subtype.val he)⟩
    · exact (open_side_no_cuff hp (h.symm ▸ forget_mem_cuff ((I c).T q') hq')).elim
  · rcases projection_cases (I c) r with hr | ⟨q', hq'⟩
    · exact (open_side_no_cuff hr (h ▸ forget_mem_cuff ((I b).T q) hq)).elim
    · have hlabel : q.val.1 = q'.val.1 := by
        by_contra hne
        exact disjoint_left.mp (D.disjoint hne) (forget_mem_cuff ((I b).T q) hq)
          (h.symm ▸ forget_mem_cuff ((I c).T q') hq')
      by_cases hsign : q.val.2 = q'.val.2
      · have hbank : q.val = q'.val := Prod.ext hlabel hsign
        have hbc : b = c := B.injective ((bank_tag A (I b) (hA b) q).symm.trans
          ((congrArg (tag A) hbank).trans (bank_tag A (I c) (hA c) q')))
        subst c
        have hqq' : q = q' := Subtype.ext hbank
        subst q'
        exact Or.inl ⟨rfl, heq_of_eq (forget_injOn_signedBoundary ((I b).T q) hq hq' h)⟩
      · exact Or.inr ⟨q, q', hq, hq', hlabel, hsign⟩

end Bolza.ThetaFamily.Dumbbell.RealizeCutCollision
