/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.BolzaFN.C7Theta.CycleEdges
import Bolza.PaperSkeleton.BolzaFN.C7Theta.SlitSphericalCaps
import Mathlib.Tactic.FinCases

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BolzaFN.C7Theta.SlitCapCycle

open Set
open GluedCurve (Space)
open SphereMarking (Sphere)
open BranchMarks (quotientMap)
open CycleEdges (cycle)
open SlitSphericalCaps (height cap)

theorem height_cycle (i : Fin 3) (p : Sphere) : height (i + 1) (cycle p) = height i p := by
  fin_cases i <;> rfl

theorem quotient_cycle (p : Space) :
    quotientMap (GlobalCycle.homeomorph p) = cycle (quotientMap p) :=
  SphereGeneratorAction.actual_action .cycle p

private theorem mem_next_cap (d : ℝ) (i : Fin 3) (p : Space) :
    quotientMap (GlobalCycle.homeomorph p) ∈ cap d (i + 1) ↔ quotientMap p ∈ cap d i := by
  change d ≤ height (i + 1) (quotientMap (GlobalCycle.homeomorph p)) ↔ d ≤ height i (quotientMap p)
  rw [quotient_cycle, height_cycle]

theorem cycle_lifted_cap (d : ℝ) (i : Fin 3) :
    GlobalCycle.homeomorph '' (quotientMap ⁻¹' cap d i : Set Space) =
      quotientMap ⁻¹' cap d (i + 1) := by
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact (mem_next_cap d i q).mpr hq
  · intro hp
    let q := GlobalCycle.homeomorph.symm p
    have he : GlobalCycle.homeomorph q = p := GlobalCycle.homeomorph.apply_symm_apply p
    have hq : quotientMap (GlobalCycle.homeomorph q) ∈ cap d (i + 1) :=
      (congrArg (fun x : Space => quotientMap x ∈ cap d (i + 1)) he).mpr hp
    exact ⟨q, (mem_next_cap d i q).mp hq, he⟩

end Bolza.PaperSkeleton.BolzaFN.C7Theta.SlitCapCycle
