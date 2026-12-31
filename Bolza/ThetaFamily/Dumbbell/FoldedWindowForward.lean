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

namespace Bolza.ThetaFamily.Dumbbell.FoldedWindowForward

open scoped UpperHalfPlane MatrixGroups
open Set Metric _root_.Topology
open HyperbolicPolygons.Lines HyperbolicPolygons.Coordinates
open PaperSkeleton.Theta (Lengths Triple)
open ThetaFamily.CuffCircle ThetaFamily.DoubleAtlasMarkedHalf
open ThetaFamily.Dumbbell.Cuffs ThetaFamily.Dumbbell.EndAxes ThetaFamily.Dumbbell.Quotient
open ThetaFamily.Dumbbell.WindowTraces ThetaFamily.Dumbbell.WindowQuotient

variable {l : Lengths} {t : Triple} {i : Fin 3} {s r : ℝ}
variable {A₀ : EndAxis l i false} {A₁ : EndAxis l i true}

private theorem trace_at {e : Bool} {A : EndAxis l i e}
    (D : EndHalf l t i e A s r) (x : pantsWindow l t i e s r)
    (v : ℝ) (hv : |v - endTime t i e s| < r)
    (hx : x.val = cuffParam (EndHexagon l i e) (endCuff i e) v) :
    (D.chart x).val = A.G v := by
  obtain ⟨hv', he⟩ := D.trace v hv
  exact (congrArg (fun p => (D.chart p).val) (Subtype.ext hx)).trans he

private theorem val_of_end_eq {e : Bool} (x : pantsWindow l t i e s r) (v : ℝ)
    (hx : (⟨endSide i e, x.val⟩ : Representatives l) = endPoint l t i e v) :
    x.val = cuffParam (EndHexagon l i e) (endCuff i e) (endTime t i e v) := by
  have hh := same_side_injective l (endSide i e) hx
  change x.val = cuffParam (EndHexagon l i e) (endCuff i e)
    (endParameter l t i e (v : AddCircle (l.val i))) at hh
  rw [endParameter_coe] at hh
  exact hh

theorem folded_forward
    (D₀ : EndHalf l t i false A₀ s r) (D₁ : EndHalf l t i true A₁ s r)
    (hd : Disjoint (window l t i false s r) (window l t i true s r))
    (E : ℍ ≃ᵢ ℍ) (hm : ∀ u : ℝ, E (A₁.G u) = A₀.G (t i - u))
    (x : pantsWindow l t i false s r) (y : pantsWindow l t i true s r)
    (h : incl l t (endSide i false) x.val = incl l t (endSide i true) y.val) :
    (D₀.chart x).val = E (D₁.chart y).val := by
  let X : window l t i false s r := ⟨⟨endSide i false, x.val⟩, ⟨x.val, x.property, rfl⟩⟩
  let Y : window l t i true s r := ⟨⟨endSide i true, y.val⟩, ⟨y.val, y.property, rfl⟩⟩
  obtain ⟨u, hx, hy⟩ := (window_cross_iff D₀ hd X Y).mp h
  have hu : endPoint l t i false u ∈ window l t i false s r := hx ▸ X.property
  obtain ⟨v, hv, rfl⟩ := (endPoint_mem_window A₀ D₀ u).mp hu
  have hv' : |endTime t i true v - endTime t i true s| < r :=
    (endTime_dist t i true v s).trans_lt hv
  rw [trace_at D₀ x v hv (val_of_end_eq x v hx),
    trace_at D₁ y (endTime t i true v) hv' (val_of_end_eq y v hy), hm]
  congr 1
  change v = t i - (t i - v)
  ring

end Bolza.ThetaFamily.Dumbbell.FoldedWindowForward
