/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.ThetaFamily.OrbitSurface.ConcreteAtlas
import Mathlib.Tactic.FieldSimp

/-! Read the centered half twists in the native Fenchel–Nielsen coordinates. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.ShortestMatching.AC0070FoldReadoutCenter

open Theta
open HyperbolicPants.Gluing (cuffIndex)
open ThetaFamily.OrbitSurface.ConcreteAtlas (thetaHexagon)

/-- The length tuple is unchanged when passing to twist ratios. -/
def pointOfHalfTwists (l : Lengths) (r : Triple) : Point :=
  ⟨l, fun i => 2 * r i / l.val i⟩

theorem halfLength_mul_ratio (l : Lengths) (r : Triple) (i : Fin 3) :
    l.val i / 2 * (pointOfHalfTwists l r).ratios i = r i := by
  change l.val i / 2 * (2 * r i / l.val i) = r i
  field_simp [(l.property i).ne']

theorem ratio_bounds (l : Lengths) (r : Triple)
    (h : ∀ i, |r i| ≤ (thetaHexagon l).length (cuffIndex i) / 2) :
    ∀ i, -(1 / 2 : ℝ) ≤ (pointOfHalfTwists l r).ratios i ∧
      (pointOfHalfTwists l r).ratios i ≤ 1 / 2 := by
  intro i
  have hi := h i
  have hlength : (thetaHexagon l).length (cuffIndex i) = l.val i / 2 :=
    HyperbolicPants.Lengths.hexagon_length l.val l.property i
  rw [hlength] at hi
  obtain ⟨hlo, hhi⟩ := abs_le.mp hi
  change -(1 / 2 : ℝ) ≤ 2 * r i / l.val i ∧ 2 * r i / l.val i ≤ 1 / 2
  exact ⟨(le_div_iff₀ (l.property i)).mpr (by linarith),
    (div_le_iff₀ (l.property i)).mpr (by linarith)⟩

/-- Dividing the full twist by the cuff length preserves the centered parameter. -/
theorem twist_eq_double (l : Lengths) (r : Triple) :
    twist (pointOfHalfTwists l r) = fun i => 2 * r i := by
  funext i
  change l.val i * (2 * r i / l.val i) = 2 * r i
  rw [mul_comm, div_mul_cancel₀ _ (l.property i).ne']

end Bolza.PaperSkeleton.ShortestMatching.AC0070FoldReadoutCenter
