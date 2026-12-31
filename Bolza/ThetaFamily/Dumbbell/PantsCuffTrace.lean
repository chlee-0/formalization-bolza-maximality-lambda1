/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThetaFamily.Dumbbell.PantsCuffCircle

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.ThetaFamily.Dumbbell.PantsCuffTrace

open Set _root_.Topology
open PaperSkeleton.Theta (Lengths Triple)
open ThetaFamily.Dumbbell.Cuffs ThetaFamily.Dumbbell.Quotient

variable (l : Lengths) (t : Triple) (i : Fin 3)

abbrev sewnCircle (u : AddCircle (l.val i)) : Dumbbell l t :=
  ThetaFamily.Dumbbell.PantsCuffCircle.sewnCircle l t i u

theorem sewnCircle_continuous : Continuous (sewnCircle l t i) :=
  ThetaFamily.Dumbbell.PantsCuffCircle.sewnCircle_continuous l t i

theorem sewnCircle_injective : Function.Injective (sewnCircle l t i) := by
  intro u v h
  rcases (proj_eq_iff (endPoint l t i false u) (endPoint l t i false v)).mp h with he | hp
  · exact endPoint_injective l t i false he
  · obtain ⟨j, e, s, hu, hv⟩ := hp
    have he := (endPoint_address hu).2
    have he' := (endPoint_address hv).2
    cases e
    · exact (Bool.false_ne_true he').elim
    · exact (Bool.false_ne_true he).elim

theorem sewnCircles_disjoint :
    Pairwise (fun i j : Fin 3 => Disjoint (range (sewnCircle l t i)) (range (sewnCircle l t j))) := by
  intro i j hij
  apply disjoint_left.mpr
  rintro x ⟨u, hu⟩ ⟨v, hv⟩
  rcases (proj_eq_iff (endPoint l t i false u) (endPoint l t j false v)).mp
      (hu.trans hv.symm) with he | hp
  · exact hij (endPoint_address he).1
  · obtain ⟨k, e, s, h₀, h₁⟩ := hp
    exact hij ((endPoint_address h₀).1.trans (endPoint_address h₁).1.symm)

abbrev cuffTrace (s : ℝ) : Dumbbell l t :=
  ThetaFamily.Dumbbell.PantsCuffCircle.cuffTrace l t i s

theorem cuffTrace_continuous : Continuous (cuffTrace l t i) :=
  ThetaFamily.Dumbbell.PantsCuffCircle.cuffTrace_continuous l t i

end Bolza.ThetaFamily.Dumbbell.PantsCuffTrace
