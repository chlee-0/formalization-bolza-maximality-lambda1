/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.ThetaFamily.Dumbbell.RealizeBankLabels
import Bolza.ThetaFamily.Dumbbell.RealizeCuffPeriod
import Bolza.ThetaFamily.Dumbbell.RealizeNativeCuff
import Bolza.ThetaFamily.Dumbbell.RealizeTwist
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

noncomputable section
set_option autoImplicit false

namespace Bolza.ThetaFamily.Dumbbell.RealizeEndArclength

open PaperSkeleton.Model PaperSkeleton.Theta
open PaperSkeleton.MetricPants.ActualCollars
open PaperSkeleton.MetricPants.ActualCutInputs
open ThetaFamily.CuffCircle
open ThetaFamily.Dumbbell.Cuffs ThetaFamily.Dumbbell.RealizeCutPants
open ThetaFamily.Dumbbell.RealizeMarkedCuts ThetaFamily.Dumbbell.RealizeCoverage
open ThetaFamily.Dumbbell.RealizeBankLabels ThetaFamily.Dumbbell.RealizeCuffArcs
open ThetaFamily.Dumbbell.RealizeCuffOrientation ThetaFamily.Dumbbell.RealizeCuffPeriod
open ThetaFamily.Dumbbell.RealizeNativeCuff ThetaFamily.Dumbbell.RealizeTwist
open ThetaFamily.Symmetry.HexagonRelabel

variable {X : GenusTwo} {l : Lengths} {D : PantsDecomposition X l}
variable {B : Bool ≃ Bool} {I : ∀ b, CutInputs D (B b)} {r : Bool → Fin 3}
variable {P : ∀ b, CutPants (I b)}

private def foot (I : ∀ b, CutInputs D (B b)) (r : Bool → Fin 3) (i : Fin 3) (e : Bool) : ℝ :=
  (I (endSide i e)).s (cuffLabel (r (endSide i e)) false (endCuff i e))

private theorem end_angle (A : Collars D) (hA : ∀ b, (I b).A = A)
    (hl : ∀ b j, (bank I r b j).val.1 = pantsLengthIndex b j)
    (M : ∀ b, MarkedCut (k := b) (I b) (r b) (P b) (firstSheet (P b)))
    (i : Fin 3) (e : Bool) (s : ℝ) :
    projectPants B I (fun b => (M b).equiv) (endPoint l 0 i e (s : AddCircle (l.val i))) =
      axisValue A i (foot I r i e + angularSign (actualSigns I r A hA hl i e) *
        ((if e then -s else s) / l.val i)) := by
  let b := endSide i e
  let j := endCuff i e
  let q := bank I r b j
  have hq : q.val.1 = i := (hl b j).trans (end_label i e)
  have hs : (if e then (0 : Triple) i - s else s) = (if e then -s else s) := by
    cases e <;> simp
  unfold endPoint
  rw [endParameter_coe, hs, cuffParam_coe, end_period]
  unfold projectPants
  dsimp only
  rw [cuff_period_formula, forget_boundaryAt_eq_axisValue]
  change axisValue (I b).A q.val.1 (foot I r i e + angularSign (actualSigns I r A hA hl i e) *
    ((if e then -s else s) / l.val i)) = _
  exact congrArg₂ (fun C (k : Fin 3) => axisValue C k
    (foot I r i e + angularSign (actualSigns I r A hA hl i e) *
      ((if e then -s else s) / l.val i))) (hA b) hq

private theorem angle_of_offset (L : ℝ) (hL : L ≠ 0) (s f : ℝ) (d e : Bool) :
    f + angularSign (if e then !d else d) * ((if e then -s else s) / L) =
      angularSign d * ((angularSign d * L * f + s) / L) := by
  cases d <;> cases e <;> simp [angularSign] <;> field_simp [hL] <;> ring

/-- In the zero-twist address the bank sign and the fold sign cancel.
Only the offsets of the two original seam feet remain. -/
theorem endArclength_of_markedCuts (A : Collars D) (hA : ∀ b, (I b).A = A)
    (hl : ∀ b j, (bank I r b j).val.1 = pantsLengthIndex b j)
    (M : ∀ b, MarkedCut (k := b) (I b) (r b) (P b) (firstSheet (P b))) :
    ∃ (cuff : ∀ i, AddCircle (l.val i) → X.val.carrier) (a : Fin 3 → Bool → ℝ),
      (∀ i, Function.Injective (cuff i)) ∧ EndArclength (projectPants B I (fun b => (M b).equiv)) cuff a := by
  let d : Fin 3 → Bool := fun i => actualSigns I r A hA hl i false
  let a : Fin 3 → Bool → ℝ := fun i e => angularSign (d i) * l.val i * foot I r i e
  refine ⟨fun i => nativeCuff A i (d i), a, fun i => nativeCuff_injective A i (d i), ?_⟩
  intro i e s
  obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective s
  change projectPants B I (fun b => (M b).equiv) (endPoint l 0 i e (s : AddCircle (l.val i))) =
    nativeCuff A i (d i) ((a i e : AddCircle (l.val i)) + (s : AddCircle (l.val i)))
  rw [end_angle A hA hl M, ← AddCircle.coe_add, nativeCuff_coe]
  have he : actualSigns I r A hA hl i e = if e then !(d i) else d i := by
    cases e
    · rfl
    · have hn : actualSigns I r A hA hl i true ≠ d i :=
        fun h => Bool.false_ne_true ((actualSigns I r A hA hl i).injective h).symm
      change actualSigns I r A hA hl i true = !(d i)
      cases h₀ : d i <;> cases h₁ : actualSigns I r A hA hl i true <;> simp_all
  rw [he]
  exact congrArg (axisValue A i) (angle_of_offset (l.val i) (l.property i).ne' s (foot I r i e) (d i) e)

end Bolza.ThetaFamily.Dumbbell.RealizeEndArclength
