/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.HyperellipticPants
public import Bolza.ThetaFamily.Dumbbell.Quotient
public import Bolza.ThetaFamily.Fold
import Mathlib.Topology.Homeomorph.Quotient
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.HyperellipticSewing

open Topology
open PaperSkeleton.Theta (Lengths Triple)
open ThetaFamily.CuffCircle
open ThetaFamily.DoubleAtlasBall (pieceInclusion)
open ThetaFamily.Dumbbell.Cuffs ThetaFamily.Dumbbell.Quotient
open HyperellipticHexagon HyperellipticPants

variable {l : Lengths} {t : Triple}

/-- The separator retains its bank. Each self-gluing exchanges its banks. -/
def endFlip (i : Fin 3) (e : Bool) : Bool := if i = 0 then e else !e

private theorem endFlip_not (i : Fin 3) (e : Bool) :
    endFlip i (!e) = !(endFlip i e) := by
  by_cases hi : i = 0 <;> simp [endFlip, hi]

private def cuffMotionReal (l : Lengths) (t : Triple) (i : Fin 3) (s : ℝ) : ℝ :=
  if i = 0 then s + l.val i / 2 else t i - l.val i / 2 - s

/-- In the global sewing coordinate the separator acts by a half shift.
On a loop, the swap of the banks gives a fold. Its offset includes the
half-period change of the local seam foot. -/
def cuffMotion (l : Lengths) (t : Triple) (i : Fin 3) (s : AddCircle (l.val i)) :
    AddCircle (l.val i) :=
  if i = 0 then s + ((l.val i / 2 : ℝ) : AddCircle (l.val i))
  else ThetaFamily.Fold.fold (l.val i) (t i - l.val i / 2) s

private theorem cuffMotion_coe (i : Fin 3) (s : ℝ) :
    cuffMotion l t i (s : AddCircle (l.val i)) =
      (cuffMotionReal l t i s : AddCircle (l.val i)) := by
  by_cases hi : i = 0
  · simp only [cuffMotion, cuffMotionReal, if_pos hi, AddCircle.coe_add]
  · simp only [cuffMotion, cuffMotionReal, if_neg hi, ThetaFamily.Fold.fold_coe]

private theorem bank_compat (i : Fin 3) (e : Bool) (s : ℝ) :
    ((l.val i / 2 + (if e then t i - s else s) : ℝ) : AddCircle (l.val i)) =
      ((if endFlip i e then t i - cuffMotionReal l t i s else cuffMotionReal l t i s : ℝ) :
        AddCircle (l.val i)) := by
  by_cases hi : i = 0
  · cases e
    · simp only [endFlip, cuffMotionReal, if_pos hi, Bool.false_eq_true, if_false, add_comm]
    · simp only [endFlip, cuffMotionReal, if_pos hi, if_pos rfl, if_true]
      rw [show l.val i / 2 + (t i - s) = (t i - (s + l.val i / 2)) + l.val i by ring,
        AddCircle.coe_add_period]
  · cases e
    · simp only [endFlip, cuffMotionReal, if_neg hi, Bool.not_false, Bool.false_eq_true,
        if_false, if_pos rfl, if_true]
      rw [show l.val i / 2 + s = t i - (t i - l.val i / 2 - s) by ring]
    · simp only [endFlip, cuffMotionReal, if_neg hi, Bool.not_true, Bool.false_eq_true,
        if_false, if_pos rfl, if_true]
      rw [show l.val i / 2 + (t i - s) = (t i - l.val i / 2 - s) + l.val i by ring,
        AddCircle.coe_add_period]

private theorem end_pantsLengthIndex (i : Fin 3) (e : Bool) :
    pantsLengthIndex (endSide i e) (endCuff i e) = i := by
  fin_cases i <;> cases e <;> decide +kernel

variable (S : ∀ b, HexagonReflection (hexagon l b))

def representativeReflection (p : Representatives l) : Representatives l :=
  ⟨p.1, pantsReflection (S p.1) p.2⟩

theorem representative_endPoint (i : Fin 3) (e : Bool) (s : AddCircle (l.val i)) :
    representativeReflection S (endPoint l t i e s) =
      endPoint l t i (endFlip i e) (cuffMotion l t i s) := by
  obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective s
  rw [cuffMotion_coe]
  have hc := congrArg (circleCast (end_period l i (endFlip i e)).symm)
    (bank_compat (l := l) (t := t) i e s)
  rw [circleCast_coe, circleCast_coe] at hc
  have hP := pantsReflection_cuff_source l (endSide i e) (S (endSide i e)) (endCuff i e)
    (if e then t i - s else s)
  dsimp only at hP
  rw [end_pantsLengthIndex] at hP
  simp only [endPoint, representativeReflection, endParameter_coe]
  refine (congrArg (Sigma.mk (endSide i e)) hP).trans ?_
  fin_cases i <;> cases e <;>
    exact congrArg (Sigma.mk _) (congrArg (cuffParam _ _) hc)

theorem representative_involutive : Function.Involutive (representativeReflection S) := by
  rintro ⟨b, p⟩
  exact congrArg (Sigma.mk b) (pantsReflection_involutive (S b) p)

private theorem preserves_sewing {p q : Representatives l}
    (h : (sewingSetoid l t).r p q) :
    (sewingSetoid l t).r (representativeReflection S p) (representativeReflection S q) := by
  rcases h with rfl | ⟨i, e, s, rfl, rfl⟩
  · exact Or.inl rfl
  · refine Or.inr ⟨i, endFlip i e, cuffMotion l t i s, representative_endPoint S i e s, ?_⟩
    simpa only [endFlip_not] using representative_endPoint (t := t) S i (!e) s

private def representativeHomeomorph : Representatives l ≃ₜ Representatives l where
  toEquiv := (representative_involutive S).toPerm _
  continuous_toFun := continuous_sigma_iff.mpr fun b =>
    continuous_sigmaMk.comp (pantsReflection (S b)).continuous
  continuous_invFun := continuous_sigma_iff.mpr fun b =>
    continuous_sigmaMk.comp (pantsReflection (S b)).continuous

/-- The pants involutions descend through the separator and both loops. -/
@[no_expose] def sewnReflection (t : Triple) : Dumbbell l t ≃ₜ Dumbbell l t :=
  Homeomorph.Quotient.congr (representativeHomeomorph S) (fun p q => by
    change (sewingSetoid l t).r p q ↔
      (sewingSetoid l t).r (representativeReflection S p) (representativeReflection S q)
    refine ⟨preserves_sewing S, fun h => ?_⟩
    have h' := preserves_sewing S h
    simpa only [representative_involutive S p, representative_involutive S q] using h')

theorem sewnReflection_proj (t : Triple) (p : Representatives l) :
    sewnReflection S t (proj l t p) = proj l t (representativeReflection S p) := by
  unfold sewnReflection representativeHomeomorph
  rfl

theorem sewnReflection_piece (t : Triple) (b c : Bool)
    (p : HyperbolicPants.Gluing.Piece (hexagon l b)) :
    sewnReflection S t (incl l t b (pieceInclusion (hexagon l b) c p)) =
      incl l t b (pieceInclusion (hexagon l b) (!c) (pieceReflection (S b) p)) := by
  change sewnReflection S t (proj l t ⟨b, pieceInclusion (hexagon l b) c p⟩) = _
  rw [sewnReflection_proj]
  change incl l t b (pantsReflection (S b) (pieceInclusion (hexagon l b) c p)) = _
  rw [pantsReflection_incl]

theorem sewnReflection_involutive (t : Triple) : Function.Involutive (sewnReflection S t) := by
  intro x
  obtain ⟨p, rfl⟩ := (proj_quotient l t).surjective x
  rw [sewnReflection_proj, sewnReflection_proj, representative_involutive S p]

end Bolza.PaperSkeleton.BersDraft.HyperellipticSewing
