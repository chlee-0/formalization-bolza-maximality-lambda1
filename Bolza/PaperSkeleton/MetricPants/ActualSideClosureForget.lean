/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.MetricPants.ActualSideClosureBoundary
public import Bolza.PaperSkeleton.MetricPants.ActualSideClosureLabels

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.MetricPants.ActualSideClosureForget

open Set Topology Model Theta
open MetricPants.ActualCollars MetricPants.CutArcLift MetricPants.CutCollarLift
open MetricPants.CutSideHomeomorph MetricPants.LiftedSides
open MetricPants.ActualSideClosureBoundary MetricPants.ActualSideClosureLabels
open scoped UpperHalfPlane

variable {X : GenusTwo} {l : Lengths} {D : PantsDecomposition X l}
variable {A : Collars D} {b : Bool} {z : ℍ} {hz : X.val.projection z ∈ D.side b}

private theorem forget_boundary_eq (q : Fin 3 ≃ Adjacent A b)
    (T : ∀ c : Adjacent A b, InwardLift hz c)
    (hfrontier : frontier (D.side b) = ⋃ i, range (D.curves i).path)
    {p p' : MetricPants.CutClosedCollar.Cut A b z}
    (hp : p ∉ cutInterior X.val (piece X.val (D.side b) z))
    (hp' : p' ∉ cutInterior X.val (piece X.val (D.side b) z))
    (he : forgetCut X.val (piece X.val (D.side b) z) p =
      forgetCut X.val (piece X.val (D.side b) z) p') : p = p' := by
  obtain ⟨c, hc⟩ := exists_mem_signedBoundary (A := A) hz hp
  obtain ⟨c', hc'⟩ := exists_mem_signedBoundary (A := A) hz hp'
  have hcc : c = c' := by
    apply adjacent_label_injective q hfrontier
    by_contra hne
    have h₁ := forget_mem_cuff (T c) hc
    have h₂ := forget_mem_cuff (T c') hc'
    exact disjoint_left.mp (D.disjoint hne) h₁ (he.symm ▸ h₂)
  subst c'
  exact forget_injOn_signedBoundary (T c) hc hc' he

/-- The signed cut over a full-frontier side has one preimage of each ambient point. -/
theorem forgetCut_injective (q : Fin 3 ≃ Adjacent A b)
    (T : ∀ c : Adjacent A b, InwardLift hz c)
    (hfrontier : frontier (D.side b) = ⋃ i, range (D.curves i).path) :
    Function.Injective (forgetCut X.val (piece X.val (D.side b) z)) := by
  intro p p' he
  have hi : p ∈ cutInterior X.val (piece X.val (D.side b) z) ↔
      p' ∈ cutInterior X.val (piece X.val (D.side b) z) := by
    rw [← forget_mem_side_iff T p, ← forget_mem_side_iff T p', he]
  by_cases hp : p ∈ cutInterior X.val (piece X.val (D.side b) z)
  · let v : cutInterior X.val (piece X.val (D.side b) z) := ⟨p, hp⟩
    let w : cutInterior X.val (piece X.val (D.side b) z) := ⟨p', hi.mp hp⟩
    have hw : sideView X.val (S := D.side b) (z := z) v =
        sideView X.val (S := D.side b) (z := z) w := Subtype.ext he
    exact congrArg Subtype.val (sideView_injective X.val (S := D.side b) (z := z) hw)
  · exact forget_boundary_eq q T hfrontier hp (fun hp' => hp (hi.mpr hp')) he

end Bolza.PaperSkeleton.MetricPants.ActualSideClosureForget
