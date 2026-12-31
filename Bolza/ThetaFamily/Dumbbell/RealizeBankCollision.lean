/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.ThetaFamily.Dumbbell.RealizeCoverage
import Bolza.ThetaFamily.Dumbbell.RealizeCutCollision
import Bolza.ThetaFamily.Dumbbell.Quotient

noncomputable section
set_option autoImplicit false

namespace Bolza.ThetaFamily.Dumbbell.RealizeBankCollision

open PaperSkeleton.Model PaperSkeleton.Theta
open PaperSkeleton.MetricPants.ActualCollars
open PaperSkeleton.MetricPants.ActualCutInputs
open PaperSkeleton.MetricPants.CutArcLift
open PaperSkeleton.MetricPants.SeamComplementCover (BaseCut)
open HyperbolicPants.Gluing
open ThetaFamily.Dumbbell.Cuffs
open ThetaFamily.Dumbbell.RealizeCoverage ThetaFamily.Dumbbell.RealizeCutCollision

private theorem bool_eq_not {e f : Bool} (h : e ≠ f) : f = !e := by
  cases e <;> cases f <;> simp_all

/-- A labelling of the signed banks by model cuff ends suffices for the
collision premise of the topological descent. Only opposite banks of the
same labelled cuff can represent a point twice. -/
theorem projectPants_collision_of_banks {X : GenusTwo} {l : Lengths}
    {D : PantsDecomposition X l} (A : Collars D) (B : Bool ≃ Bool)
    (I : ∀ b, CutInputs D (B b)) (hA : ∀ b, (I b).A = A)
    (F : ∀ b, Pants (hexagon l b) ≃ₜ BaseCut D (B b) (I b).z)
    (sign : Fin 3 → (Bool ≃ Bool))
    (hbank : ∀ (b : Bool) (p : Pants (hexagon l b)) (q : Adjacent (I b).A (B b))
      (i : Fin 3), q.val.1 = i → F b p ∈ signedBoundary (I b).hz q →
      ∃ s : AddCircle (l.val i),
        (⟨b, p⟩ : Representatives l) = endPoint l 0 i (sign i q.val.2) s) :
    ∀ x y, projectPants B I F x = projectPants B I F y → x = y ∨
      ∃ (i : Fin 3) (e : Bool) (s u : AddCircle (l.val i)),
        x = endPoint l 0 i e s ∧ y = endPoint l 0 i (!e) u := by
  rintro ⟨b, p⟩ ⟨c, r⟩ h
  rcases forgetCut_collision A B I hA (F b p) (F c r) h with
    ⟨hbc, he⟩ | ⟨q, q', hq, hq', hi, hs⟩
  · subst c
    have hpr : p = r := (F b).injective (eq_of_heq he)
    exact Or.inl (congrArg (Sigma.mk b) hpr)
  · let i := q.val.1
    obtain ⟨s, hx⟩ := hbank b p q i rfl hq
    obtain ⟨u, hy⟩ := hbank c r q' i hi.symm hq'
    have hsign : sign i q'.val.2 = !(sign i q.val.2) :=
      bool_eq_not (fun he => hs ((sign i).injective he))
    rw [hsign] at hy
    exact Or.inr ⟨i, sign i q.val.2, s, u, hx, hy⟩

end Bolza.ThetaFamily.Dumbbell.RealizeBankCollision
