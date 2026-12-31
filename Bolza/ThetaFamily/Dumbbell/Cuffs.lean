/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThetaFamily.DoubleCuffs
public import Bolza.PaperSkeleton.Theta
public import Mathlib.Topology.Constructions
import Mathlib.Tactic.FinCases

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.ThetaFamily.Dumbbell.Cuffs

open Set
open HyperbolicPolygons.Hexagon HyperbolicPants.Gluing
open PaperSkeleton.Theta (Lengths Triple)
open ThetaFamily.CuffCircle ThetaFamily.DoubleCuffs

/-- The length labels of the two nonseparating curves. -/
def loopIndex : Bool → Fin 3
  | false => 1
  | true => 2

def pantsLengthIndex (b : Bool) (j : Fin 3) : Fin 3 :=
  if j = 0 then 0 else loopIndex b

def pantsLengths (l : Lengths) (b : Bool) : Lengths :=
  ⟨fun j => l.val (pantsLengthIndex b j), fun j => l.property (pantsLengthIndex b j)⟩

/-- The same hexagon constructor as `OrbitSurface.ConcreteAtlas.thetaHexagon`,
with lengths `(l₀, lₖ, lₖ)` on side `b`. -/
def hexagon (l : Lengths) (b : Bool) : RightAngledHexagon :=
  HyperbolicPants.Lengths.hexagon (pantsLengths l b).val (pantsLengths l b).property

theorem pants_period (l : Lengths) (b : Bool) (j : Fin 3) :
    period (hexagon l b) j = l.val (pantsLengthIndex b j) :=
  period_eq (pantsLengths l b).val (pantsLengths l b).property j

abbrev Representatives (l : Lengths) := Σ b : Bool, Pants (hexagon l b)

theorem same_side_injective (l : Lengths) (b : Bool) :
    Function.Injective (@Sigma.mk Bool (fun c => Pants (hexagon l c)) b) :=
  @sigma_mk_injective Bool (fun c => Pants (hexagon l c)) b

/-- The pants side of an endpoint of the gluing with index `i`. -/
def endSide (i : Fin 3) (e : Bool) : Bool :=
  if i = 0 then e else if i = 1 then false else true

/-- The local cuff of an endpoint of the gluing with index `i`. -/
def endCuff (i : Fin 3) (e : Bool) : Fin 3 :=
  if i = 0 then 0 else if e then 2 else 1

theorem end_period (l : Lengths) (i : Fin 3) (e : Bool) :
    period (hexagon l (endSide i e)) (endCuff i e) = l.val i := by
  rw [pants_period]
  apply congrArg l.val
  fin_cases i <;> cases e <;> decide +kernel

private def address (b : Bool) (j : Fin 3) : Fin 3 × Bool :=
  (pantsLengthIndex b j, if j = 0 then b else if j = 1 then false else true)

private theorem address_end (i : Fin 3) (e : Bool) :
    address (endSide i e) (endCuff i e) = (i, e) := by
  fin_cases i <;> cases e <;> decide +kernel

private theorem end_address (b : Bool) (j : Fin 3) :
    (endSide (address b j).1 (address b j).2, endCuff (address b j).1 (address b j).2) =
      (b, j) := by
  fin_cases j <;> cases b <;> decide +kernel

def circleCast {a b : ℝ} (h : a = b) : AddCircle a ≃ₜ AddCircle b := by
  subst b
  exact Homeomorph.refl _

theorem circleCast_coe {a b : ℝ} (h : a = b) (s : ℝ) :
    circleCast h (s : AddCircle a) = (s : AddCircle b) := by
  subst b
  rfl

/-- The first end uses `s`, and the second uses the oriented fold `t i - s`. -/
def endParameter (l : Lengths) (t : Triple) (i : Fin 3) (e : Bool) :
    AddCircle (l.val i) ≃ₜ AddCircle (period (hexagon l (endSide i e)) (endCuff i e)) :=
  (if e then (Fold.fold (l.val i) (t i)).toHomeomorph else Homeomorph.refl _).trans
    (circleCast (end_period l i e).symm)

theorem endParameter_coe (l : Lengths) (t : Triple) (i : Fin 3) (e : Bool) (s : ℝ) :
    endParameter l t i e (s : AddCircle (l.val i)) =
      ((if e then t i - s else s : ℝ) :
        AddCircle (period (hexagon l (endSide i e)) (endCuff i e))) := by
  cases e
  · exact circleCast_coe (end_period l i false).symm s
  · exact circleCast_coe (end_period l i true).symm (t i - s)

def endPoint (l : Lengths) (t : Triple) (i : Fin 3) (e : Bool)
    (s : AddCircle (l.val i)) : Representatives l :=
  ⟨endSide i e, cuffParam (hexagon l (endSide i e)) (endCuff i e) (endParameter l t i e s)⟩

theorem endPoint_continuous (l : Lengths) (t : Triple) (i : Fin 3) (e : Bool) :
    Continuous (endPoint l t i e) :=
  continuous_sigmaMk.comp ((cuffParam_continuous _ _).comp (endParameter l t i e).continuous)

theorem endPoint_injective (l : Lengths) (t : Triple) (i : Fin 3) (e : Bool) :
    Function.Injective (endPoint l t i e) := by
  intro s u h
  apply (endParameter l t i e).injective
  apply cuffParam_injective (hexagon l (endSide i e)) (endCuff i e)
  exact same_side_injective l (endSide i e) h

private theorem cuff_address {l : Lengths} {b c : Bool} {i j : Fin 3}
    {s : AddCircle (period (hexagon l b) i)} {u : AddCircle (period (hexagon l c) j)}
    (h : (⟨b, cuffParam (hexagon l b) i s⟩ : Representatives l) =
      ⟨c, cuffParam (hexagon l c) j u⟩) : b = c ∧ i = j := by
  have hb : b = c := congrArg Sigma.fst h
  subst c
  refine ⟨rfl, ?_⟩
  by_contra hne
  have he := eq_of_heq (Sigma.mk.inj_iff.mp h).2
  exact (disjoint_left.mp (cuffParam_disjoint (hexagon l b) hne))
    (mem_range_self s) ⟨u, he.symm⟩

/-- A representative can belong to only one end of the cuff pairing. -/
theorem endPoint_address {l : Lengths} {t : Triple} {i j : Fin 3} {e f : Bool}
    {s : AddCircle (l.val i)} {u : AddCircle (l.val j)}
    (h : endPoint l t i e s = endPoint l t j f u) : i = j ∧ e = f := by
  obtain ⟨hb, hc⟩ := cuff_address h
  have haddr := (address_end i e).symm.trans
    ((congrArg₂ address hb hc).trans (address_end j f))
  exact Prod.mk.inj haddr

theorem endPoint_on_cuff {l : Lengths} {t : Triple} {i : Fin 3} {e b : Bool}
    {s : AddCircle (l.val i)} {p : Pants (hexagon l b)}
    (h : endPoint l t i e s = ⟨b, p⟩) : ∃ j, p ∈ range (cuffParam (hexagon l b) j) := by
  have hb : endSide i e = b := congrArg Sigma.fst h
  subst b
  exact ⟨endCuff i e, endParameter l t i e s, same_side_injective l (endSide i e) h⟩

theorem cuff_has_end (l : Lengths) (t : Triple) (b : Bool) (j : Fin 3)
    (s : AddCircle (period (hexagon l b) j)) :
    ∃ (i : Fin 3) (e : Bool) (u : AddCircle (l.val i)),
      endPoint l t i e u = ⟨b, cuffParam (hexagon l b) j s⟩ := by
  let i := (address b j).1
  let e := (address b j).2
  have h : (endSide i e, endCuff i e) = (b, j) := end_address b j
  have hb := congrArg Prod.fst h
  have hj := congrArg Prod.snd h
  let p := circleCast (congrArg₂ (fun b j => period (hexagon l b) j) hb hj)
  let u := (endParameter l t i e).symm (p.symm s)
  refine ⟨i, e, u, ?_⟩
  change (⟨endSide i e, cuffParam (hexagon l (endSide i e)) (endCuff i e)
      (endParameter l t i e ((endParameter l t i e).symm (p.symm s)))⟩ :
    Representatives l) = _
  rw [Homeomorph.apply_symm_apply]
  change (⟨endSide i e, cuffParam (hexagon l (endSide i e)) (endCuff i e) (p.symm s)⟩ :
    Representatives l) = _
  -- The circle cast is the identity once the labels agree.
  -- Keep the two label equalities explicit while changing the dependent indices.
  have goal {b' : Bool} {j' : Fin 3} (hb' : b' = b) (hj' : j' = j) :
      (⟨b', cuffParam (hexagon l b') j'
          ((circleCast (congrArg₂ (fun b j => period (hexagon l b) j) hb' hj')).symm s)⟩ :
        Representatives l) = ⟨b, cuffParam (hexagon l b) j s⟩ := by
    subst b'
    subst j'
    rfl
  exact goal hb hj

end Bolza.ThetaFamily.Dumbbell.Cuffs
