/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThetaFamily.Dumbbell.WindowQuotient
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.ThetaFamily.Dumbbell.FoldedWindowBackward

open scoped UpperHalfPlane MatrixGroups
open Set Metric _root_.Topology
open HyperbolicPolygons.Lines HyperbolicPolygons.Coordinates
open PaperSkeleton.Theta (Lengths Triple)
open ThetaFamily.CuffCircle ThetaFamily.DoubleAtlasMarkedHalf
open ThetaFamily.Dumbbell.Cuffs ThetaFamily.Dumbbell.EndAxes ThetaFamily.Dumbbell.Quotient
open ThetaFamily.Dumbbell.WindowTraces ThetaFamily.Dumbbell.WindowQuotient

variable {l : Lengths} {t : Triple} {i : Fin 3} {s r : ℝ}
variable {A₀ : EndAxis l i false} {A₁ : EndAxis l i true}

theorem folded_backward
    (D₀ : EndHalf l t i false A₀ s r) (D₁ : EndHalf l t i true A₁ s r)
    (E : ℍ ≃ᵢ ℍ) (hm : ∀ u : ℝ, E (A₁.G u) = A₀.G (t i - u))
    (hscore : ∀ z : ℍ, form (coord (E z)) (EndLine l i false).outward =
      -form (coord z) (EndLine l i true).outward)
    (x : pantsWindow l t i false s r) (y : pantsWindow l t i true s r)
    (h : (D₀.chart x).val = E (D₁.chart y).val) :
    incl l t (endSide i false) x.val = incl l t (endSide i true) y.val := by
  have hx : form (coord (D₀.chart x).val) (EndLine l i false).outward ≤ 0 :=
    (D₀.chart x).property.2
  have hy : 0 ≤ form (coord (D₀.chart x).val) (EndLine l i false).outward := by
    rw [h, hscore]
    exact neg_nonneg.mpr (D₁.chart y).property.2
  have hz : (D₀.chart x).val ∈ range A₀.G :=
    A₀.carrier.symm ▸ (le_antisymm hx hy :
      (D₀.chart x).val ∈ (EndLine l i false).carrier)
  obtain ⟨v, hv⟩ := hz
  have hv₀ : |v - s| < r := by
    have hb : dist (D₀.chart x).val (A₀.G s) < r := (D₀.chart x).property.1
    rwa [← hv, A₀.iso.dist_eq, Real.dist_eq] at hb
  have hv₁ : |endTime t i true v - endTime t i true s| < r :=
    (endTime_dist t i true v s).trans_lt hv₀
  obtain ⟨h₀, he₀⟩ := D₀.trace v hv₀
  obtain ⟨h₁, he₁⟩ := D₁.trace (endTime t i true v) hv₁
  have hx' : x.val = cuffParam (EndHexagon l i false) (endCuff i false) v :=
    congrArg Subtype.val (D₀.chart.injective (Subtype.ext (hv.symm.trans he₀.symm)))
  have hE : E (A₁.G (endTime t i true v)) = A₀.G v := by
    rw [hm]
    congr 1
    change t i - (t i - v) = v
    ring
  have hy' : y.val = cuffParam (EndHexagon l i true) (endCuff i true) (endTime t i true v) :=
    congrArg Subtype.val (D₁.chart.injective (Subtype.ext (E.injective
      (h.symm.trans (hv.symm.trans (hE.symm.trans (congrArg E he₁).symm))))))
  rw [hx', hy']
  have hg := glue_eq l t i (v : AddCircle (l.val i))
  change incl l t (endSide i false) (cuffParam _ _ (endParameter l t i false v)) =
    incl l t (endSide i true) (cuffParam _ _ (endParameter l t i true v)) at hg
  simpa only [endParameter_coe, endTime, Bool.false_eq_true, if_false, if_true] using hg

end Bolza.ThetaFamily.Dumbbell.FoldedWindowBackward
