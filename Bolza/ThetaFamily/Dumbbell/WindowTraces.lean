/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThetaFamily.Dumbbell.EndAxes
public import Bolza.ThetaFamily.DoubleAtlasMarkedHalf

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.ThetaFamily.Dumbbell.WindowTraces

open Set Metric Topology
open HyperbolicPants.Gluing
open PaperSkeleton.Theta (Lengths Triple)
open ThetaFamily.CuffCircle ThetaFamily.DoubleAtlasMarkedHalf
open ThetaFamily.Dumbbell.Cuffs ThetaFamily.Dumbbell.EndAxes

def endTime (t : Triple) (i : Fin 3) (e : Bool) (s : ℝ) : ℝ :=
  if e then t i - s else s

theorem endTime_involutive (t : Triple) (i : Fin 3) (e : Bool) :
    Function.Involutive (endTime t i e) := by
  intro s
  cases e
  · rfl
  · exact sub_sub_self _ _

theorem endTime_dist (t : Triple) (i : Fin 3) (e : Bool) (u s : ℝ) :
    |endTime t i e u - endTime t i e s| = |u - s| := by
  cases e
  · rfl
  · change |t i - u - (t i - s)| = _
    rw [show t i - u - (t i - s) = -(u - s) by ring, abs_neg]

abbrev EndHalf (l : Lengths) (t : Triple) (i : Fin 3) (e : Bool)
    (A : EndAxis l i e) (s r : ℝ) :=
  MarkedHalf (EndHexagon l i e) (endCuff i e) A.G (endTime t i e s) r

def pantsWindow (l : Lengths) (t : Triple) (i : Fin 3) (e : Bool) (s r : ℝ) :
    Set (Pants (EndHexagon l i e)) :=
  ball (cuffParam (EndHexagon l i e) (endCuff i e) (endTime t i e s)) r

/-- The open collar window at one end, as a subset of the representative space. -/
def window (l : Lengths) (t : Triple) (i : Fin 3) (e : Bool) (s r : ℝ) :
    Set (Representatives l) :=
  Sigma.mk (endSide i e) '' pantsWindow l t i e s r

variable {l : Lengths} {t : Triple} {i : Fin 3} {e : Bool} {s r : ℝ}

theorem window_open : IsOpen (window l t i e s r) := by
  have hm : IsOpenMap (@Sigma.mk Bool (fun b => Pants (hexagon l b)) (endSide i e)) :=
    isOpenMap_sigmaMk
  exact hm _ isOpen_ball

theorem window_mem_iff {p : Pants (EndHexagon l i e)} :
    (⟨endSide i e, p⟩ : Representatives l) ∈ window l t i e s r ↔
      p ∈ pantsWindow l t i e s r := by
  constructor
  · rintro ⟨q, hq, he⟩
    exact same_side_injective l (endSide i e) he ▸ hq
  · exact fun h => ⟨p, h, rfl⟩

theorem nearArc_endParameter (u : AddCircle (l.val i)) :
    nearArc (period (EndHexagon l i e) (endCuff i e)) (endTime t i e s) r
      (endParameter l t i e u) ↔ nearArc (l.val i) s r u := by
  constructor
  · rintro ⟨a, ha, he⟩
    let v := endTime t i e a
    have hv : endTime t i e v = a := endTime_involutive t i e a
    refine ⟨v, ?_, (endParameter l t i e).injective ?_⟩
    · rw [← endTime_dist t i e v s, hv]
      exact ha
    · exact (endParameter_coe l t i e v).trans
        ((congrArg (fun w : ℝ => (w : AddCircle (period (EndHexagon l i e) (endCuff i e))))
          hv).trans he)
  · rintro ⟨a, ha, rfl⟩
    exact ⟨endTime t i e a, (endTime_dist t i e a s).trans_lt ha,
      (endParameter_coe l t i e a).symm⟩

theorem endPoint_mem_window (A : EndAxis l i e) (D : EndHalf l t i e A s r)
    (u : AddCircle (l.val i)) :
    endPoint l t i e u ∈ window l t i e s r ↔ nearArc (l.val i) s r u :=
  window_mem_iff.trans ((marked_half_mem D A.iso A.carrier _).trans (nearArc_endParameter u))

private theorem labels_injective (i j : Fin 3) (e f : Bool) :
    endSide i e = endSide j f → endCuff i e = endCuff j f → i = j ∧ e = f := by
  fin_cases i <;> fin_cases j <;> cases e <;> cases f <;> decide +kernel

private theorem cuff_in_window_address {b : Bool} {j : Fin 3}
    (A : EndAxis l i e) (D : EndHalf l t i e A s r)
    {u : AddCircle (period (hexagon l b) j)}
    (h : (⟨b, cuffParam (hexagon l b) j u⟩ : Representatives l) ∈ window l t i e s r) :
    b = endSide i e ∧ j = endCuff i e := by
  obtain ⟨p, hp, he⟩ := h
  have hb : b = endSide i e := (congrArg Sigma.fst he).symm
  subst b
  have hq := same_side_injective l (endSide i e) he
  refine ⟨rfl, ?_⟩
  by_contra hj
  exact D.other_cuffs j hj u (hq ▸ hp)

theorem endPoint_window_address (A : EndAxis l i e) (D : EndHalf l t i e A s r)
    {j : Fin 3} {f : Bool} {u : AddCircle (l.val j)}
    (h : endPoint l t j f u ∈ window l t i e s r) : j = i ∧ f = e := by
  obtain ⟨hb, hj⟩ := cuff_in_window_address A D h
  exact labels_injective j i f e hb hj

end Bolza.ThetaFamily.Dumbbell.WindowTraces
