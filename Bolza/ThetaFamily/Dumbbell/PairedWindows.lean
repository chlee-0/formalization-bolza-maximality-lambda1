/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThetaFamily.Dumbbell.WindowTraces
import Bolza.ThetaFamily.Dumbbell.CollarWindows
import Mathlib.Tactic.FinCases

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.ThetaFamily.Dumbbell.PairedWindows

open Set Metric Topology
open HyperbolicPants.Gluing
open PaperSkeleton.Theta (Lengths Triple)
open ThetaFamily.DoubleAtlasRawHalf
open ThetaFamily.Dumbbell.Cuffs ThetaFamily.Dumbbell.EndAxes
open ThetaFamily.Dumbbell.WindowTraces ThetaFamily.Dumbbell.CollarWindows

variable {l : Lengths} {t : Triple} {i : Fin 3} {s r : ℝ}

def windowHomeomorph (e : Bool) :
    ↥(pantsWindow l t i e s r) ≃ₜ ↥(window l t i e s r) := by
  have hm : IsEmbedding (@Sigma.mk Bool (fun b => Pants (hexagon l b)) (endSide i e)) :=
    IsEmbedding.sigmaMk
  exact hm.homeomorphImage (pantsWindow l t i e s r)

private theorem window_disjoint_of_ne (h : endSide i false ≠ endSide i true) :
    Disjoint (window l t i false s r) (window l t i true s r) := by
  refine disjoint_left.mpr ?_
  rintro _ ⟨p, _, rfl⟩ ⟨q, _, hq⟩
  exact h (congrArg Sigma.fst hq).symm

private theorem same_side_window_disjoint {b : Bool} {U V : Set (Pants (hexagon l b))}
    (h : Disjoint U V) : Disjoint (Sigma.mk b '' U : Set (Representatives l)) (Sigma.mk b '' V) := by
  refine disjoint_left.mpr ?_
  rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, he⟩
  exact disjoint_left.mp h hp (same_side_injective l b he ▸ hq)

theorem exists_paired_windows (l : Lengths) (t : Triple) (i : Fin 3)
    (A₀ : EndAxis l i false) (A₁ : EndAxis l i true) (s : ℝ) :
    ∃ r > 0, Disjoint (window l t i false s r) (window l t i true s r) ∧
      ∃ (D₀ : EndHalf l t i false A₀ s r) (D₁ : EndHalf l t i true A₁ s r),
        MarkedPieces D₀ ∧ MarkedPieces D₁ := by
  fin_cases i
  · obtain ⟨r, hr, _, D₀, D₁, h₀, h₁⟩ :=
      paired_marked_halves A₀ A₁ s (t 0 - s) 1 zero_lt_one
    exact ⟨r, hr, window_disjoint_of_ne Bool.false_ne_true, D₀, D₁, h₀, h₁⟩
  · have hne : (1 : Fin 3) ≠ 2 := by decide +kernel
    obtain ⟨r, hr, hd, D₀, D₁, h₀, h₁⟩ :=
      disjoint_marked_halves hne A₀ A₁ s (t 1 - s)
    exact ⟨r, hr, same_side_window_disjoint (b := false) hd, D₀, D₁, h₀, h₁⟩
  · have hne : (1 : Fin 3) ≠ 2 := by decide +kernel
    obtain ⟨r, hr, hd, D₀, D₁, h₀, h₁⟩ :=
      disjoint_marked_halves hne A₀ A₁ s (t 2 - s)
    exact ⟨r, hr, same_side_window_disjoint (b := true) hd, D₀, D₁, h₀, h₁⟩

end Bolza.ThetaFamily.Dumbbell.PairedWindows
