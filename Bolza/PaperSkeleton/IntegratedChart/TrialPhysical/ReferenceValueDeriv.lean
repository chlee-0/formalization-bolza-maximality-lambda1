/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.IntegratedChart.TrialPhysical.ReferenceJet
import Bolza.PaperSkeleton.IntegratedChart.TrialPhysical.SquareValue
import Bolza.PaperSkeleton.IntegratedChart.TrialSquare.Base

/-! The stored parity and sheet jets differentiate the exact scalar trial. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.IntegratedChart.TrialPhysical.ReferenceValueDeriv

open KYFiniteReplay.Analytic (Basis trialColumn)
open KYFiniteReplay.Basic (Trial)
open PaperSkeleton.Theta (Triple)
open TrialRows (Plane Piece basisJet)
open TrialSquare.Base (blockJet sheetJet)
open LengthMap (rot dot)
open LengthMap.Program (om)
open ReferenceJet (extension_deriv)
open SquareValue (value sheetSign)

open private P TrialRows.Q T rotate seamFactor cuffData φ evenMode oddMode
  from Bolza.PaperSkeleton.IntegratedChart.TrialRows
open private scalarColumns scalarColumns_apply
  from Bolza.PaperSkeleton.IntegratedChart.TrialPhysical.ReferenceJet

private theorem rotate_diff (i : Fin 3) : Differentiable ℝ (rotate i) := by
  have h (a b : ℝ) : Differentiable ℝ (rot a b) := by
    unfold rot
    fun_prop
  fin_cases i
  · exact differentiable_id
  · exact h _ _
  · exact h _ _

private theorem cuff_deriv (i j : Fin 3) {f : ℝ → ℝ} {d r : ℝ}
    (hf : HasDerivAt f d r) :
    HasDerivAt (fun t => cuffData i f j t) (if i = j then d else 0) r := by
  by_cases h : i = j
  · simpa only [cuffData, ite_eq_left h] using hf
  · simpa only [cuffData, ite_eq_right h] using hasDerivAt_const r (0 : ℝ)

theorem basis_deriv (s : Piece) (x : Plane) (k : Basis) :
    HasFDerivAt (fun y => (basisJet s y k).1)
      (scalarColumns (basisJet s x k).2.1 (om s x * (basisJet s x k).2.2)) x := by
  have hP : Differentiable ℝ P := by unfold P; fun_prop
  have hQ : Differentiable ℝ TrialRows.Q := by unfold TrialRows.Q; fun_prop
  have hT : Differentiable ℝ T := by unfold T; fun_prop
  have hS : Differentiable ℝ seamFactor := by
    suffices h : ContDiff ℝ 1 seamFactor from h.differentiable one_ne_zero
    unfold seamFactor
    apply contDiff_prod
    intro i _
    unfold dot
    fun_prop
  have hφ (i : Fin 3) :
      HasFDerivAt (fun y => (φ i s y).1)
        (scalarColumns (φ i s x).2.1 (om s x * (φ i s x).2.2)) x := by
    refine extension_deriv (hP.comp (rotate_diff i)) (fun j r => ?_) s x
    have h := cuff_deriv i j (hasDerivAt_const r (1 : ℝ))
    simpa only [ite_self] using h
  cases k with
  | inl i =>
    by_cases hi : i.val < 2
    · by_cases h0 : i.val = 0
      · simp only [basisJet, dite_eq_left hi, ite_eq_left h0, Prod.smul_fst,
          Prod.fst_sub, smul_eq_mul]
        refine (((hφ 1).sub (hφ 2)).const_mul (1 / 2 : ℝ)).congr_fderiv ?_
        apply ContinuousLinearMap.ext
        intro v
        simp [scalarColumns_apply, smul_eq_mul]
        ring
      · simp only [basisJet, dite_eq_left hi, ite_eq_right h0, Prod.smul_fst,
          Prod.fst_sub, smul_eq_mul]
        refine (((((hφ 0).const_mul 2).sub (hφ 1)).sub (hφ 2)).const_mul (1 / 4 : ℝ)).congr_fderiv ?_
        apply ContinuousLinearMap.ext
        intro v
        simp [scalarColumns_apply, smul_eq_mul]
        ring
    · let j : Fin 3 := ⟨i.val - 2, by have hi := i.isLt; omega⟩
      simp only [basisJet, dite_eq_right hi]
      change HasFDerivAt (fun y => (evenMode j s y).1)
        (scalarColumns (evenMode j s x).2.1 (om s x * (evenMode j s x).2.2)) x
      refine extension_deriv (hQ.comp (rotate_diff j)) (fun l r => cuff_deriv j l ?_) s x
      have hd := (Real.hasDerivAt_cos (Real.pi * r)).comp r ((hasDerivAt_id r).const_mul Real.pi)
      exact hd.congr_deriv (by ring)
  | inr i =>
    have hd : HasFDerivAt (fun y => (oddMode i s y).1)
        (scalarColumns (oddMode i s x).2.1 (om s x * (oddMode i s x).2.2)) x := by
      refine extension_deriv (hS.mul (hT.comp (rotate_diff i))) (fun l r => cuff_deriv i l ?_) s x
      have h := (Real.hasDerivAt_sin (Real.pi * r)).comp r ((hasDerivAt_id r).const_mul Real.pi)
      exact h.congr_deriv (by ring)
    simp only [basisJet, Prod.smul_fst, smul_eq_mul]
    refine (hd.const_mul (1 / 4 : ℝ)).congr_fderiv ?_
    apply ContinuousLinearMap.ext
    intro v
    simp [scalarColumns_apply, smul_eq_mul]
    ring

theorem block_deriv {n : ℕ} (b : Fin n → Basis) (a : Fin n → ℝ) (s : Piece) (x : Plane) :
    HasFDerivAt (fun y => (blockJet b a s y).1)
      (scalarColumns (blockJet b a s x).2.1 (om s x * (blockJet b a s x).2.2)) x := by
  refine (HasFDerivAt.fun_sum (u := Finset.univ) fun i _ =>
    (basis_deriv s x (b i)).const_mul (a i)).congr_fderiv ?_
  apply ContinuousLinearMap.ext
  intro v
  simp only [blockJet, scalarColumns_apply, sum_apply,
    smul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- The physical square trial differentiates to the stored sheet jet, with
the second square direction scaled by the chart's second-column weight. -/
theorem value_deriv (u : Triple) (z : Trial) (b : Bool) (s : Piece) (x : Plane) :
    HasFDerivAt (value u z b s)
      (scalarColumns (sheetJet b (trialColumn u z) s x).2.1
        (om s x * (sheetJet b (trialColumn u z) s x).2.2)) x := by
  have he := block_deriv Sum.inl (fun i => trialColumn u z (.inl i)) s x
  have ho := block_deriv Sum.inr (fun i => trialColumn u z (.inr i)) s x
  have h := he.add (ho.const_mul (sheetSign b))
  change HasFDerivAt (fun y => (blockJet Sum.inl (fun i => trialColumn u z (.inl i)) s y).1 +
    sheetSign b * (blockJet Sum.inr (fun i => trialColumn u z (.inr i)) s y).1) _ x
  refine h.congr_fderiv ?_
  apply ContinuousLinearMap.ext
  intro v
  cases b <;> simp [sheetJet, sheetSign, scalarColumns_apply, smul_eq_mul] <;> ring

end Bolza.PaperSkeleton.IntegratedChart.TrialPhysical.ReferenceValueDeriv

#print axioms Bolza.PaperSkeleton.IntegratedChart.TrialPhysical.ReferenceValueDeriv.basis_deriv
#print axioms Bolza.PaperSkeleton.IntegratedChart.TrialPhysical.ReferenceValueDeriv.block_deriv
#print axioms Bolza.PaperSkeleton.IntegratedChart.TrialPhysical.ReferenceValueDeriv.value_deriv
