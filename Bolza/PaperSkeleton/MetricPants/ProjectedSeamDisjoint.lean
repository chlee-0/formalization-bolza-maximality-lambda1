/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.MetricPants.LiftedSeamCrossing
public import Bolza.PaperSkeleton.MetricPants.SeamLiftTranslate

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.MetricPants.ProjectedSeamDisjoint

open Set Model Theta
open MetricPants.ActualCollars MetricPants.BoundaryOrbits MetricPants.LiftedSides
open MetricPants.CutPieceCover MetricPants.SeamLiftData MetricPants.SeamLiftTranslate
open MetricPants.LiftedSeamCrossing

variable {X : GenusTwo} {l : Lengths} {D : PantsDecomposition X l}
variable {A : Collars D} {b : Bool} {z : UpperHalfPlane}

abbrev projectedReference (S : SeamLift A b z) :=
  cutProject X.val (piece X.val (D.side b) z) ∘ S.reference

abbrev projectedSegment (S : SeamLift A b z) :=
  cutProject X.val (piece X.val (D.side b) z) ∘ S.segment

theorem reference_injective_of_projection (S : SeamLift A b z)
    (hi : Function.Injective (projectedReference S)) : Function.Injective (referencePath S) := by
  intro s t h
  exact hi (congrArg (cutProject X.val (piece X.val (D.side b) z)) (Subtype.ext h))

private theorem reference_ranges_disjoint_of_projections (S T : SeamLift A b z)
    (hd : Disjoint (range (projectedReference S)) (range (projectedReference T))) :
    Disjoint (range (referencePath S)) (range (referencePath T)) := by
  rw [disjoint_left] at hd ⊢
  rintro w ⟨s, hs⟩ ⟨t, ht⟩
  have he : S.reference s = T.reference t := Subtype.ext (hs.trans ht.symm)
  apply hd (mem_range_self s)
  refine ⟨t, ?_⟩
  exact congrArg (cutProject X.val (piece X.val (D.side b) z)) he.symm

theorem projectedReference_translate (S : SeamLift A b z)
    (k : stabilizer X.val (piece X.val (D.side b) z)) :
    projectedReference (translate S k) = projectedReference S := by
  funext t
  exact cutProject_moveClosed X.val _ k (S.reference t)

/-- Perpendiculars in disjoint proper reference classes remain disjoint
in the closed cut quotient. Here the reference arcs are oriented to
start on their common signed cuff. -/
theorem projected_seams_disjoint (hz : X.val.projection z ∈ D.side b) (S T : SeamLift A b z)
    {q₀ q₁ q₂ : Adjacent A b} (h₀₁ : q₀ ≠ q₁) (h₀₂ : q₀ ≠ q₂) (h₁₂ : q₁ ≠ q₂)
    (hS₀ : cuffLabel hz S.startAxis = q₀) (hS₁ : cuffLabel hz S.endAxis = q₁)
    (hT₀ : cuffLabel hz T.startAxis = q₀) (hT₁ : cuffLabel hz T.endAxis = q₂)
    (hSi : Function.Injective (projectedReference S)) (hTi : Function.Injective (projectedReference T))
    (hd : Disjoint (range (projectedReference S)) (range (projectedReference T))) :
    Disjoint (range (projectedSegment S)) (range (projectedSegment T)) := by
  apply disjoint_left.mpr
  rintro v ⟨s, hs⟩ ⟨t, ht⟩
  obtain ⟨k, hk⟩ := (cutProject_eq_iff X.val _ (T.segment t) (S.segment s)).mp (ht.trans hs.symm)
  let T' := translate T k
  have hr : projectedReference T' = projectedReference T := projectedReference_translate T k
  have hT'₀ : cuffLabel hz T'.startAxis = q₀ := (cuffLabel_translateAxis hz T.startAxis k).trans hT₀
  have hT'₁ : cuffLabel hz T'.endAxis = q₂ := (cuffLabel_translateAxis hz T.endAxis k).trans hT₁
  have haxis {U V : BoundaryLift A b z} {a c : Adjacent A b}
      (hu : cuffLabel hz U = a) (hv : cuffLabel hz V = c) (hn : a ≠ c) : U.axis ≠ V.axis :=
    axes_ne_of_labels_ne hz (fun h => hn (hu.symm.trans (h.trans hv)))
  exact lifted_seams_ne S T' hz (haxis hS₀ hS₁ h₀₁) (haxis hT'₀ hT'₁ h₀₂)
    (haxis hS₀ hT'₁ h₀₂) (haxis hS₁ hT'₀ (Ne.symm h₀₁)) (haxis hS₁ hT'₁ h₁₂)
    (reference_injective_of_projection S hSi) (reference_injective_of_projection T' (hr.symm ▸ hTi))
    (reference_ranges_disjoint_of_projections S T' (hr.symm ▸ hd)) s t hk.symm

end Bolza.PaperSkeleton.MetricPants.ProjectedSeamDisjoint
