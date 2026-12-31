/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYFiniteReplay.PhaseConvexity
import Bolza.KYFiniteReplay.PhaseTriangle
import Mathlib.Tactic.Choose

set_option autoImplicit false

namespace Bolza.KYFiniteReplay.PhaseReduction

open PhaseConvexity (three_vertices value)
open PhaseTriangle (twist_weights vertex)

/-- A bound on the 27 vertex choices bounds the score at the actual twists.
The separate quadratic hypothesis identifies the two diagonal coefficients
for each phase pair and requires them to be nonnegative. -/
theorem score_le_of_vertices (f : (Fin 3 → ℝ × ℝ) → ℝ)
    (a b u : Fin 3 → ℝ) (ha : ∀ i, a i ≤ u i) (hb : ∀ i, u i ≤ b i)
    (hWidth : ∀ i, b i - a i ≤ 1 / 2)
    (hForm : ∀ q i, ∃ A B L M C : ℝ, 0 ≤ A ∧ 0 ≤ B ∧
      ∀ r, f (Function.update q i r) = value A B L M C r)
    {upper : ℝ}
    (hBound : ∀ pick : Fin 3 → Fin 3,
      f (fun i => vertex (Real.pi * a i) (Real.pi * b i) (pick i)) ≤ upper) :
    f (fun i => (Real.cos (Real.pi * u i), Real.sin (Real.pi * u i))) ≤ upper := by
  choose w hw hsum hx hy using fun i => twist_weights (ha i) (hb i) (hWidth i)
  obtain ⟨pick, hPick⟩ := three_vertices f
    (fun i => (Real.cos (Real.pi * u i), Real.sin (Real.pi * u i)))
    (fun i => vertex (Real.pi * a i) (Real.pi * b i)) w hw hsum hx hy hForm
  exact hPick.trans (hBound pick)

end Bolza.KYFiniteReplay.PhaseReduction

#print axioms Bolza.KYFiniteReplay.PhaseReduction.score_le_of_vertices
