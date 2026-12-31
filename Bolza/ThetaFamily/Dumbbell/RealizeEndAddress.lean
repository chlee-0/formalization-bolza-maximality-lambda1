/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThetaFamily.Dumbbell.Cuffs
import Mathlib.Tactic.FinCases

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.ThetaFamily.Dumbbell.RealizeEndAddress

open PaperSkeleton.Theta (Lengths)
open ThetaFamily.CuffCircle ThetaFamily.Dumbbell.Cuffs

/-- The model end bit of a local cuff on one of the two model pants. -/
def endBit (b : Bool) (j : Fin 3) : Bool :=
  if j = 0 then b else if j = 2 then true else false

theorem address_of_end (i : Fin 3) (e : Bool) :
    endBit (endSide i e) (endCuff i e) = e := by
  fin_cases i <;> cases e <;> decide +kernel

theorem end_of_address (b : Bool) (j : Fin 3) :
    (endSide (pantsLengthIndex b j) (endBit b j),
      endCuff (pantsLengthIndex b j) (endBit b j)) = (b, j) := by
  cases b <;> fin_cases j <;> decide +kernel

private theorem cuff_cast_eq {l : Lengths} {b b' : Bool} {j j' : Fin 3}
    (hb : b' = b) (hj : j' = j)
    (v : AddCircle (period (hexagon l b') j')) (s : AddCircle (period (hexagon l b) j))
    (h : circleCast (congrArg₂ (fun c k => period (hexagon l c) k) hb hj) v = s) :
    (⟨b', cuffParam (hexagon l b') j' v⟩ : Representatives l) = ⟨b, cuffParam (hexagon l b) j s⟩ := by
  subst b'
  subst j'
  change v = s at h
  exact congrArg (fun z => (⟨b, cuffParam (hexagon l b) j z⟩ : Representatives l)) h

theorem local_cuff_has_end {l : Lengths} (b : Bool) (j : Fin 3)
    (s : AddCircle (period (hexagon l b) j)) :
    ∃ u : AddCircle (l.val (pantsLengthIndex b j)),
      endPoint l 0 (pantsLengthIndex b j) (endBit b j) u = ⟨b, cuffParam (hexagon l b) j s⟩ := by
  let i := pantsLengthIndex b j
  let e := endBit b j
  have hb : endSide i e = b := congrArg Prod.fst (end_of_address b j)
  have hj : endCuff i e = j := congrArg Prod.snd (end_of_address b j)
  let cast := circleCast (congrArg₂ (fun c k => period (hexagon l c) k) hb hj)
  obtain ⟨v, hv⟩ := cast.surjective s
  obtain ⟨u, hu⟩ := (endParameter l 0 i e).surjective v
  refine ⟨u, ?_⟩
  change (⟨endSide i e, cuffParam (hexagon l (endSide i e)) (endCuff i e)
    (endParameter l 0 i e u)⟩ : Representatives l) = _
  rw [hu]
  exact cuff_cast_eq hb hj v s hv

end Bolza.ThetaFamily.Dumbbell.RealizeEndAddress
