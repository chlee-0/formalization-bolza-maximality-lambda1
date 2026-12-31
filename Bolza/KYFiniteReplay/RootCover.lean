/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.KYFiniteReplay.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! The initial forty cells of the order-22 replay, before any trims.
The cover uses the length and twist bounds of the physical admissible region. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.KYFiniteReplay.RootCover

open Basic
open Bolza.PaperSkeleton.Theta (Point)
open Bolza.PaperSkeleton.ThetaCoordinates (coordinates)

def signedInterval : Bool → Interval
  | true => ⟨0, 1 / 2⟩
  | false => ⟨-(1 / 2), 0⟩

def cell (a b c : Fin 3) (positive₁ positive₂ : Bool) : Cell :=
  ⟨⟨273 / 100, 26 / 25, Fin.cases a.val (Fin.cases b.val fun _ => c.val)⟩,
    Fin.cases (signedInterval true)
      (Fin.cases (signedInterval positive₁) fun _ => signedInterval positive₂)⟩

/-- Lexicographic length triples followed by the four sign classes in the
storage order of the exact tree. All interval endpoints are included. -/
def roots : List Cell :=
  (List.finRange 3).flatMap fun a =>
    (List.finRange 3).flatMap fun b =>
      (List.finRange 3).flatMap fun c =>
        if a ≤ b ∧ b ≤ c then
          [cell a b c true true, cell a b c true false,
           cell a b c false true, cell a b c false false]
        else []

theorem roots_length : roots.length = 40 := by decide

private theorem cell_mem {a b c : Fin 3} (hab : a ≤ b) (hbc : b ≤ c)
    (positive₁ positive₂ : Bool) : cell a b c positive₁ positive₂ ∈ roots := by
  unfold roots
  refine List.mem_flatMap.mpr ⟨a, by simp, List.mem_flatMap.mpr ⟨b, by simp,
    List.mem_flatMap.mpr ⟨c, by simp, ?_⟩⟩⟩
  rw [ite_eq_left ⟨hab, hbc⟩]
  cases positive₁ <;> cases positive₂ <;> simp

private noncomputable def index (x : ℝ) : Fin 3 := by
  classical
  exact if x ≤ 377 / 100 then 0 else if x ≤ 481 / 100 then 1 else 2

private theorem index_mono : Monotone index := by
  classical
  intro x y hxy
  unfold index
  split_ifs <;> first | decide | (exfalso; linarith)

private theorem length_bounds {x : ℝ} (lo : 2.73 < x) (hi : x < 5.46) :
    ((273 / 100 + 26 / 25 * ((index x).val : ℚ) : ℚ) : ℝ) ≤ x ∧
      x ≤ ((273 / 100 + 26 / 25 * ((index x).val : ℚ) + 26 / 25 : ℚ) : ℝ) := by
  classical
  norm_num at lo hi
  unfold index
  split_ifs <;> norm_num <;> constructor <;> linarith

private theorem twist_bounds {u : ℝ} (lo : -(1 / 2 : ℝ) ≤ u) (hi : u ≤ 1 / 2) :
    (signedInterval (decide (0 ≤ u))).contains u := by
  by_cases hu : 0 ≤ u
  · simpa [hu, signedInterval, Interval.contains] using And.intro hu hi
  · simpa [hu, signedInterval, Interval.contains] using And.intro lo (le_of_lt (lt_of_not_ge hu))

/-- The entire ordered admissible region is covered by the forty initial cells. -/
theorem covers (p : Point) (hOrder : Monotone p.lengths.val)
    (hLength : ∀ i, 2.73 < p.lengths.val i ∧ p.lengths.val i < 5.46)
    (hZero : 0 ≤ p.ratios 0)
    (hTwist : ∀ i, -(1 / 2 : ℝ) ≤ p.ratios i ∧ p.ratios i ≤ 1 / 2) :
    ∃ Q ∈ roots, Q.active (coordinates p) := by
  let j (i : Fin 3) := index (p.lengths.val i)
  let Q := cell (j 0) (j 1) (j 2) (decide (0 ≤ p.ratios 1)) (decide (0 ≤ p.ratios 2))
  have hIndex (i : Fin 3) : Q.lengths.index i = (j i).val := by
    fin_cases i <;> rfl
  refine ⟨Q, cell_mem (index_mono (hOrder (by decide))) (index_mono (hOrder (by decide))) _ _,
    ?_, ?_⟩
  · intro i k hik
    rw [hIndex, hIndex]
    exact index_mono (hOrder hik)
  · intro axis
    cases axis with
    | inl i =>
      change (Q.lengths.lo i : ℝ) ≤ p.lengths.val i ∧
        p.lengths.val i ≤ (Q.lengths.hi i : ℝ)
      have h := length_bounds (hLength i).1 (hLength i).2
      simp only [LengthCell.hi, LengthCell.lo, hIndex, j]
      exact h
    | inr i =>
      change (Q.twists i).contains (p.ratios i)
      fin_cases i
      · simpa [Q, cell, signedInterval, Interval.contains] using And.intro hZero (hTwist 0).2
      · exact twist_bounds (hTwist 1).1 (hTwist 1).2
      · exact twist_bounds (hTwist 2).1 (hTwist 2).2

end Bolza.KYFiniteReplay.RootCover

#print axioms Bolza.KYFiniteReplay.RootCover.roots_length
#print axioms Bolza.KYFiniteReplay.RootCover.covers
