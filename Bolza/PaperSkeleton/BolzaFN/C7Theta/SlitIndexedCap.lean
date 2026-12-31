/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.BolzaFN.C7Theta.SlitCapCycle
import Bolza.PaperSkeleton.BolzaFN.C7Theta.SlitCapCuff
import Mathlib.Tactic.FinCases

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BolzaFN.C7Theta.SlitIndexedCap

open Set
open GluedCurve (Space)
open BranchMarks (quotientMap)
open SlitSphericalCaps (cap height caps_disjoint edge_subset_interior_cap)
open SlitLocalCoverChart (parameterDisk parameterChart)
open CycleEdges (cycle cycle_edge)

def lifted (d : ℝ) (i : Fin 3) : Set Space := quotientMap ⁻¹' cap d i

private def turn : Space ≃ₜ Space := GlobalCycle.homeomorph

private def motion (i : Fin 3) : Space ≃ₜ Space :=
  ![Homeomorph.refl Space, turn, turn.trans turn] i

private theorem motion_height (i : Fin 3) (x : Space) :
    height i (quotientMap (motion i x)) = height 0 (quotientMap x) := by
  fin_cases i
  · rfl
  · change height (0 + 1) (quotientMap (turn x)) = _
    exact (congrArg (height (0 + 1)) (SlitCapCycle.quotient_cycle x)).trans
      (SlitCapCycle.height_cycle 0 (quotientMap x))
  · change height (1 + 1) (quotientMap (turn (turn x))) = _
    exact ((congrArg (height (1 + 1)) (SlitCapCycle.quotient_cycle (turn x))).trans
      (SlitCapCycle.height_cycle 1 (quotientMap (turn x)))).trans
      ((congrArg (height (0 + 1)) (SlitCapCycle.quotient_cycle x)).trans
        (SlitCapCycle.height_cycle 0 (quotientMap x)))

private theorem cycle_mem_edge (i : Fin 3) (q : SphereMarking.Sphere) :
    cycle q ∈ Matching.edge (i + 1) ↔ q ∈ Matching.edge i := by
  rw [← cycle_edge]
  constructor
  · rintro ⟨y, hy, he⟩
    exact cycle.injective he ▸ hy
  · intro h
    exact ⟨q, h, rfl⟩

private theorem motion_edge (i : Fin 3) (x : Space) :
    quotientMap (motion i x) ∈ Matching.edge i ↔ quotientMap x ∈ Matching.edge 0 := by
  fin_cases i
  · rfl
  · change quotientMap (turn x) ∈ Matching.edge (0 + 1) ↔ _
    change quotientMap (GlobalCycle.homeomorph x) ∈ Matching.edge (0 + 1) ↔ _
    rw [SlitCapCycle.quotient_cycle]
    exact cycle_mem_edge 0 _
  · change quotientMap (turn (turn x)) ∈ Matching.edge (1 + 1) ↔ _
    change quotientMap (GlobalCycle.homeomorph (GlobalCycle.homeomorph x)) ∈
      Matching.edge (1 + 1) ↔ _
    rw [SlitCapCycle.quotient_cycle (GlobalCycle.homeomorph x), cycle_mem_edge 1,
      SlitCapCycle.quotient_cycle x]
    exact cycle_mem_edge 0 _

private def liftMotion (d : ℝ) (i : Fin 3) : lifted d 0 ≃ₜ lifted d i := by
  refine ((motion i).image _).trans (Homeomorph.setCongr ?_)
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    change d ≤ height i (quotientMap (motion i y))
    rw [motion_height]
    exact hy
  · intro hx
    let y := (motion i).symm x
    refine ⟨y, ?_, (motion i).apply_symm_apply x⟩
    change d ≤ height 0 (quotientMap y)
    rw [← motion_height i y, (motion i).apply_symm_apply x]
    exact hx

/-- Use the same parameter on each cap after the cyclic permutation. -/
def chart {d : ℝ} (hd : 3 / 4 ≤ d) (h₁ : d < 1) (i : Fin 3) :
    parameterDisk d ≃ₜ lifted d i :=
  (parameterChart hd h₁).trans (liftMotion d i)

private theorem chart_val {d : ℝ} (hd : 3 / 4 ≤ d) (h₁ : d < 1) (i : Fin 3)
    (w : parameterDisk d) :
    (chart hd h₁ i w).val = motion i (parameterChart hd h₁ w).val := rfl

theorem chart_same_quotient {d : ℝ} (hd : 3 / 4 ≤ d) (h₁ : d < 1) (i : Fin 3)
    {v w : parameterDisk d}
    (h : quotientMap (parameterChart hd h₁ v).val = quotientMap (parameterChart hd h₁ w).val) :
    quotientMap (chart hd h₁ i v).val = quotientMap (chart hd h₁ i w).val := by
  rw [chart_val, chart_val]
  fin_cases i
  · exact h
  · change quotientMap (GlobalCycle.homeomorph _) = quotientMap (GlobalCycle.homeomorph _)
    rw [SlitCapCycle.quotient_cycle, SlitCapCycle.quotient_cycle, h]
  · change quotientMap (GlobalCycle.homeomorph (GlobalCycle.homeomorph _)) =
      quotientMap (GlobalCycle.homeomorph (GlobalCycle.homeomorph _))
    simp only [SlitCapCycle.quotient_cycle, h]

theorem chart_height {d : ℝ} (hd : 3 / 4 ≤ d) (h₁ : d < 1) (i : Fin 3)
    (w : parameterDisk d) :
    height i (quotientMap (chart hd h₁ i w).val) =
      height 0 (quotientMap (parameterChart hd h₁ w).val) :=
  motion_height i _

theorem chart_cuff_iff {d : ℝ} (hd : 3 / 4 ≤ d) (h₁ : d < 1) (i : Fin 3)
    (w : parameterDisk d) :
    quotientMap (chart hd h₁ i w).val ∈ Matching.edge i ↔ ‖w.val.val‖ = 1 :=
  (motion_edge i _).trans (SlitCapCuff.parameter_cuff_iff hd h₁ w)

theorem mem_other_edge_false {d : ℝ} (hd : 3 / 4 ≤ d) (h₁ : d < 1)
    {i j : Fin 3} (hij : i ≠ j) {x : Space} (hx : x ∈ lifted d i) :
    quotientMap x ∉ Matching.edge j := by
  intro he
  exact disjoint_left.mp (caps_disjoint hd hij) hx
    (interior_subset (edge_subset_interior_cap h₁ j he))

end Bolza.PaperSkeleton.BolzaFN.C7Theta.SlitIndexedCap
