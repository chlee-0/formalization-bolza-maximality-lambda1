/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYFiniteReplay.Order22TrialSlot

/-! Supply the model domain and the stored coefficient checks for the
physical trial node certificate at each concrete replay slot. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.KYFiniteReplay.Order22TrialEvaluation

open KYBall.KYNativeZQuadrature (Rule)
open PaperSkeleton.Theta (Lengths)
open PaperSkeleton.IntegratedChart
open LengthMap (HalfLengths ofLen_len)
open LengthBlockEnclosure (lengths_in_range)
open LengthTaylor (near_block)
open TrialTaylor.Rule (EvaluatedBlock center radius Ne nodes)
open Order22LengthInputs (blockAt)
open Order22BlockInputs (centerIndex center_grid center_bounds)
open Order22TrialCoefficientData (Slot data)
open Order22TrialCoefficientCheck (tableBounds)
open Order22TrialSlot (EvaluatedRule)

private theorem lookup (i : Slot) :
    Order22Data.data.blocks[i.val]? = some (blockAt i) :=
  Array.getElem?_eq_getElem i.isLt

/-- The existing physical length model, with the stored grid witness. -/
def model (i : Slot) (l : Lengths) (hl : (blockAt i).contains l) : HalfLengths :=
  Order22TrialInputs.lengthModel (blockAt i) (center_bounds (lookup i)) l hl

theorem model_domain (i : Slot) (l : Lengths) (hl : (blockAt i).contains l) :
    (∀ j, |(blockAt i).xi l j| ≤ 1) ∧
      (∀ j, Ne (center (centerIndex (blockAt i) j)) radius
        ((blockAt i).xi l j) ((model i l hl).len j)) ∧
      (∀ j, |(model i l hl).len j| ≤ 4) := by
  have hcenter := center_bounds (lookup i)
  have hupper (j : Fin 3) : l.val j ≤ 3.51 :=
    (lengths_in_range (blockAt i) l hl hcenter j).2
  have hlen : (model i l hl).len = l.val := ofLen_len l.val l.property hupper
  have hgrid := center_grid (lookup i)
  refine ⟨hl, ?_, ?_⟩
  · intro j
    have hcoord : (blockAt i).xi l j =
        (l.val j - (2795 + 130 * (centerIndex (blockAt i) j : ℝ)) / 1000) /
          (65 / 1000) := by
      rw [Analytic.Block.xi, (hgrid j).2]
      push_cast <;> rfl
    rw [hlen, hcoord]
    exact near_block (centerIndex (blockAt i) j) (by rw [← hcoord]; exact hl j)
  · intro j
    rw [hlen, abs_of_pos (l.property j)]
    exact (hupper j).trans (by norm_num)

/-- At a fitted slot, the physical node certificate supplies the rule bound
using the already checked coefficient table. -/
theorem evaluated_rule (i : Slot) (Q : Rule 23) {u : ℕ} (hu : u ≤ (data i).u)
    (evaluate : ∀ (l : Lengths) (hl : (blockAt i).contains l),
      (∀ j, |(blockAt i).xi l j| ≤ 1) →
      (∀ j, Ne (center (centerIndex (blockAt i) j)) radius
        ((blockAt i).xi l j) ((model i l hl).len j)) →
      (∀ j, |(model i l hl).len j| ≤ 4) →
      EvaluatedBlock (data i) ((blockAt i).xi l) u
        (nodes Q.nodes Q.weights (model i l hl))) : EvaluatedRule i Q := by
  intro l hl
  obtain ⟨hξ, hNear, hLen⟩ := model_domain i l hl
  obtain ⟨ns, hNodes, hModel, hBudget, hEntries⟩ := evaluate l hl hξ hNear hLen
  change TrialTaylor.Compare.RuleBound (data i) ((blockAt i).xi l)
    (nodes Q.nodes Q.weights (model i l hl))
  rw [← hNodes]
  have hTable := tableBounds i
  exact TrialTaylor.Compare.trial_block hModel hBudget hEntries
    ⟨hTable.Hη, hu, hTable.cP, hTable.cQ⟩

end Bolza.KYFiniteReplay.Order22TrialEvaluation

#print axioms Bolza.KYFiniteReplay.Order22TrialEvaluation.model_domain
#print axioms Bolza.KYFiniteReplay.Order22TrialEvaluation.evaluated_rule
