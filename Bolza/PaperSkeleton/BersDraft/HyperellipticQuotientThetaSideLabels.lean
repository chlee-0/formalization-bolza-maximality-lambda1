/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.Incidence
public import Bolza.PaperSkeleton.MetricPants.ActualCutInputs

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientThetaSideLabels

open Model Theta MetricPants.ActualCollars MetricPants.ActualCutInputs Incidence

variable {X : GenusTwo} {l : Lengths} {D : PantsDecomposition X l}

private theorem tag_hits (a b : Bool) (hne : a ≠ b) (c : Bool) : a = c ∨ b = c := by
  cases a <;> cases b <;> cases c <;> simp_all

private theorem side_label_bijective (A : Collars D) (b : Bool)
    (hm : ∀ i, Mixed A i) : Function.Bijective (fun q : Adjacent A b => q.val.1) := by
  constructor
  · rintro ⟨⟨i, s⟩, hi⟩ ⟨⟨j, t⟩, hj⟩ he
    change i = j at he
    subst j
    have hs := (tag_iff A (i, s) b).mpr hi
    have ht := (tag_iff A (i, t) b).mpr hj
    have hst : s = t := by
      cases s <;> cases t
      · rfl
      · exact (hm i (hs.trans ht.symm)).elim
      · exact (hm i (ht.trans hs.symm)).elim
      · rfl
    exact Subtype.ext (Prod.ext rfl hst)
  · intro i
    rcases tag_hits _ _ (hm i) b with h | h
    · exact ⟨⟨(i, false), (tag_iff A (i, false) b).mp h⟩, rfl⟩
    · exact ⟨⟨(i, true), (tag_iff A (i, true) b).mp h⟩, rfl⟩

/-- Each all-mixed cut side has one bank over each ambient cuff. The
cyclic labels of its hexagons therefore give a permutation of the cuff labels. -/
@[no_expose] def cutLabels {b : Bool} (I : CutInputs D b)
    (hm : ∀ i, Mixed I.A i) : Equiv.Perm (Fin 3) :=
  I.q.trans (Equiv.ofBijective _ (side_label_bijective I.A b hm))

theorem cutLabels_apply {b : Bool} (I : CutInputs D b) (hm : ∀ i, Mixed I.A i) (i : Fin 3) :
    cutLabels I hm i = (I.q i).val.1 := by
  unfold cutLabels
  rfl

/-- The two banks with the same ambient cuff label have opposite signs. -/
theorem opposite_theta_bank_signs (A : Collars D) (i : Fin 3) (s t : Bool)
    (hs : tag A (i, s) = false) (ht : tag A (i, t) = true) : s = !t := by
  have hne : s ≠ t := by
    intro he
    rw [he, ht] at hs
    exact Bool.false_ne_true hs.symm
  cases s <;> cases t <;> simp_all

end Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientThetaSideLabels
