/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThetaFamily.Symmetry.MarkedPantsCongruence
public import Bolza.ThetaFamily.Symmetry.DoubleDescent
public import Bolza.ThetaFamily.Symmetry.SignedFolds
import Mathlib.Tactic.NormNum

@[expose] public section

namespace Bolza.ThetaFamily.Symmetry.SignedDouble

open scoped UpperHalfPlane
open HyperbolicPants.Gluing
open PaperSkeleton.Theta (Lengths Triple permute)
open ThetaFamily.CuffCircle
open ThetaFamily.Double
open ThetaFamily.DoubleAtlasBall (pieceInclusion)
open ThetaFamily.OrbitSurface.ConcreteAtlas (thetaHexagon)
open ThetaFamily.Symmetry.DoubleDescent (descend descend_incl)
open ThetaFamily.Symmetry.MarkedPantsCongruence (exists_marked_pants_congruence)
open ThetaFamily.Symmetry.PantsCongruence (sheet)
open ThetaFamily.Symmetry.SignedFolds

/-- Descend the signed cuff permutation to both sewn copies. The formula
on each piece records the same ambient isometry for the chart comparison. -/
theorem exists_signed_double_homeomorph (l : Lengths) (t : Triple) (σ : Equiv.Perm (Fin 3))
    (s : ℝ) (hs : s = 1 ∨ s = -1) :
    let H := thetaHexagon l
    let K := thetaHexagon (permute l σ)
    let u : Triple := fun i => s * t (σ i)
    ∃ (flip : Bool) (f : ℍ ≃ᵢ ℍ) (E : Piece H ≃ᵢ Piece K) (F : Double H t ≃ₜ Double K u),
      (∀ p, (E p).val = f p.val) ∧
      ∀ b c p, F (incl H t b (pieceInclusion H c p)) =
        incl K u b (pieceInclusion K (sheet flip c) (E p)) := by
  dsimp only
  let H := thetaHexagon l
  let K := thetaHexagon (permute l σ)
  let u : Triple := fun i => s * t (σ i)
  obtain ⟨flip, f, E, e, a, hE, hp, ha, he⟩ := exists_marked_pants_congruence l σ s hs
  have hperiod (i : Fin 3) : period K i = l.val (σ i) :=
    period_eq (permute l σ).val (permute l σ).property i
  have ha' (i : Fin 3) : a i = 0 ∨ a i = period K i / 2 := by
    rw [hperiod]
    exact ha i
  have hne : s ≠ 0 := by
    rcases hs with rfl | rfl <;> norm_num
  let e₀ := e.toHomeomorph
  have he₀ : ∀ (i : Fin 3) (r : ℝ),
      e₀ (cuffParam H (σ i) (r : AddCircle (period H (σ i)))) =
        cuffParam K i ((a i + s * r : ℝ) : AddCircle (period K i)) := he
  let hf := respects_folds e₀ σ t s a ha' he₀
  let hi := symm_respects_folds e₀ σ t s a hne ha' he₀
  refine ⟨flip, f, E, descend e₀ hf hi, hE, fun b c p => ?_⟩
  rw [descend_incl]
  exact congrArg (incl K u b) (hp c p)

end Bolza.ThetaFamily.Symmetry.SignedDouble
