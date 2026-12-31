/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.Reference
public import Bolza.PaperSkeleton.GenusArea

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.AllGenera
open Model GenusArea

/-- Yang--Yau with the genus-dependent conformal degree bound. -/
def YangYau : Prop :=
  ∀ (X : Surface) (g : ℕ), HasGenus X g → 3 ≤ g →
    lambda1 X * area X ≤ 8 * Real.pi * (((g + 1) / 2 + 1 : ℕ) : ℝ)

/-- Topological classification supplies the Euler genus for each closed oriented surface. -/
def GenusExhaustion : Prop := ∀ X : Surface, ∃ g : ℕ, HasGenus X g

theorem yang_yau_le_three (yangYau : YangYau) (X : Surface) (g : ℕ)
    (hg : HasGenus X g) (h3 : 3 ≤ g) : lambda1 X ≤ 3 := by
  have h := yangYau X g hg h3
  rw [area_of_genus X g hg] at h
  have hπ : 0 < 4 * Real.pi := by positivity
  have h3' : (3 : ℝ) ≤ g := by exact_mod_cast h3
  have hden : (0 : ℝ) < (g : ℝ) - 1 := by linarith
  have ha : lambda1 X * ((g : ℝ) - 1) ≤ 2 * (((g + 1) / 2 + 1 : ℕ) : ℝ) := by
    apply le_of_mul_le_mul_left _ hπ
    convert h using 1 <;> ring
  have hd : 2 * (((g + 1) / 2 + 1 : ℕ) : ℝ) ≤ (g : ℝ) + 3 := by
    exact_mod_cast (show 2 * ((g + 1) / 2 + 1) ≤ g + 3 by omega)
  have hb : (g : ℝ) + 3 ≤ 3 * ((g : ℝ) - 1) := by linarith
  exact le_of_mul_le_mul_right (ha.trans (hd.trans hb)) hden

end Bolza.PaperSkeleton.AllGenera
