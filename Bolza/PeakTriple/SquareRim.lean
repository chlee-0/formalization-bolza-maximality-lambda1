/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PeakTriple.ModelSector
public import Bolza.PeakTriple.SectorRim
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PeakTriple.SquareRim

open Set Topology ModelSector SectorRim

def corner : Fin 4 → ℂ := ![⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 1⟩, ⟨0, 1⟩]

/-- Lower rim, right bank, upper rim, and left bank in order. -/
def side (i : Fin 4) (t : unitInterval) : ℂ :=
  (![⟨(t : ℝ), 0⟩, ⟨1, (t : ℝ)⟩, ⟨1 - (t : ℝ), 1⟩, ⟨0, 1 - (t : ℝ)⟩] : Fin 4 → ℂ) i

theorem side_mem (i : Fin 4) (t : unitInterval) : side i t ∈ frontier square := by
  rw [square_frontier]
  fin_cases i
  · exact Or.inl ⟨t.property, Or.inl rfl⟩
  · exact Or.inr ⟨Or.inr rfl, t.property⟩
  · exact Or.inl ⟨(unitInterval.symm t).property, Or.inr rfl⟩
  · exact Or.inr ⟨Or.inl rfl, (unitInterval.symm t).property⟩

private theorem side_cover (p : ℂ) (h : p ∈ frontier square) : ∃ i t, side i t = p := by
  rcases (square_frontier p).mp h with ⟨hre, him | him⟩ | ⟨hre | hre, him⟩
  · exact ⟨0, ⟨p.re, hre⟩, Complex.ext rfl him.symm⟩
  · refine ⟨2, unitInterval.symm ⟨p.re, hre⟩, Complex.ext ?_ him.symm⟩
    change 1 - (1 - p.re) = p.re
    ring
  · refine ⟨3, unitInterval.symm ⟨p.im, him⟩, Complex.ext hre.symm ?_⟩
    change 1 - (1 - p.im) = p.im
    ring
  · exact ⟨1, ⟨p.im, him⟩, Complex.ext hre.symm rfl⟩

private theorem side_contact {i j : Fin 4} {t u : unitInterval} (hij : i ≠ j)
    (h : side i t = side j u) : t = 0 ∨ t = 1 := by
  have hr := congrArg Complex.re h
  have hi := congrArg Complex.im h
  have at_zero (h : (t : ℝ) = 0) : t = 0 ∨ t = 1 := Or.inl (Subtype.ext h)
  have at_one (h : (t : ℝ) = 1) : t = 0 ∨ t = 1 := Or.inr (Subtype.ext h)
  fin_cases i <;> fin_cases j <;> try exact (hij rfl).elim
  · exact at_one hr
  · exact ((zero_ne_one : (0 : ℝ) ≠ 1) hi).elim
  · exact at_zero hr
  · exact at_zero hi
  · exact at_one hi
  · exact ((one_ne_zero : (1 : ℝ) ≠ 0) hr).elim
  · exact ((one_ne_zero : (1 : ℝ) ≠ 0) hi).elim
  · change 1 - (t : ℝ) = 1 at hr
    exact at_zero (by linarith)
  · change 1 - (t : ℝ) = 0 at hr
    exact at_one (by linarith)
  · change 1 - (t : ℝ) = 0 at hi
    exact at_one (by linarith)
  · exact ((zero_ne_one : (0 : ℝ) ≠ 1) hr).elim
  · change 1 - (t : ℝ) = 1 at hi
    exact at_zero (by linarith)

@[no_expose] def square_marking : Marking (frontier square) := by
  have hs (i : Fin 4) : side i 0 = corner i := by
    fin_cases i
    · rfl
    · rfl
    · exact Complex.ext (sub_zero (1 : ℝ)) rfl
    · exact Complex.ext rfl (sub_zero (1 : ℝ))
  have hf (i : Fin 4) : side i 1 = corner (i + 1) := by
    fin_cases i
    · rfl
    · rfl
    · exact Complex.ext (sub_self (1 : ℝ)) rfl
    · exact Complex.ext rfl (sub_self (1 : ℝ))
  apply of_ambient corner side (fun i => hs i ▸ side_mem i 0) side_mem hs hf ?_ ?_ ?_ side_cover side_contact
  · intro i j h
    have hr := congrArg Complex.re h
    have hi := congrArg Complex.im h
    have h01 : (0 : ℝ) ≠ 1 := zero_ne_one
    have h10 : (1 : ℝ) ≠ 0 := one_ne_zero
    fin_cases i <;> fin_cases j
    all_goals first | rfl | exact (h01 hr).elim | exact (h10 hr).elim |
      exact (h01 hi).elim | exact (h10 hi).elim
  · intro i t u h
    have hr := congrArg Complex.re h
    have hi := congrArg Complex.im h
    apply Subtype.ext
    fin_cases i
    · exact hr
    · exact hi
    · change 1 - (t : ℝ) = 1 - (u : ℝ) at hr
      linarith
    · change 1 - (t : ℝ) = 1 - (u : ℝ) at hi
      linarith
  · intro i
    let E := Complex.equivRealProdCLM.toHomeomorph
    apply E.isEmbedding.continuous_iff.mpr
    fin_cases i
    · exact continuous_subtypeVal.prodMk continuous_const
    · exact continuous_const.prodMk continuous_subtypeVal
    · exact (continuous_const.sub continuous_subtypeVal).prodMk continuous_const
    · exact continuous_const.prodMk (continuous_const.sub continuous_subtypeVal)

private theorem square_marking_val_local (j : Fin 4) (t : unitInterval) :
    (square_marking.edge j t).val = side j t := rfl

theorem square_marking_val (j : Fin 4) (t : unitInterval) :
    (square_marking.edge j t).val = side j t := square_marking_val_local j t

def horizontal (b : Bool) : Fin 4 := if b then 2 else 0

def height (b : Bool) : unitInterval := if b then 1 else 0

theorem side_height (b : Bool) (t : unitInterval) : (side (horizontal b) t).im = (height b : ℝ) := by
  cases b <;> rfl

theorem horizontal_cover (b : Bool) (z : square) (h : z.val.im = (height b : ℝ)) :
    ∃ t : unitInterval, side (horizontal b) t = z.val := by
  cases b
  · exact ⟨⟨z.val.re, z.property.1⟩, Complex.ext rfl h.symm⟩
  · refine ⟨unitInterval.symm ⟨z.val.re, z.property.1⟩, Complex.ext ?_ h.symm⟩
    change 1 - (1 - z.val.re) = z.val.re
    ring

end Bolza.PeakTriple.SquareRim
