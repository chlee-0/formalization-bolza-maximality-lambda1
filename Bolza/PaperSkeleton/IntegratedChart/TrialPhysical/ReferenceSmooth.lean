/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.IntegratedChart.TrialPhysical.ReferenceLipschitz

/-! Scalar regularity for the exact reference trial in its four pieces. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.IntegratedChart.TrialPhysical.ReferenceSmooth

open Set
open KYFiniteReplay.Analytic (Basis trialColumn)
open KYFiniteReplay.Basic (Trial)
open PaperSkeleton.Theta (Triple)
open LengthMap (bolza bolza_len closedSq rot dot lip_of_contDiffAt)
open TrialRows (Plane Piece basisJet)
open SquareValue (value sheetSign)
open scoped NNReal

open private P TrialRows.Q T rotate seamFactor cuffData extension polynomialJet φ evenMode oddMode
  from Bolza.PaperSkeleton.IntegratedChart.TrialRows

private theorem rot_smooth (a b : ℝ) : ContDiff ℝ 1 (rot a b) := by
  unfold rot
  fun_prop

private theorem rotate_smooth (i : Fin 3) : ContDiff ℝ 1 (rotate i) := by
  fin_cases i
  · exact contDiff_id
  · exact rot_smooth _ _
  · exact rot_smooth _ _

private def piecePoint (s : Piece) : Plane → Plane :=
  match s with
  | none => bolza.Z none
  | some _ => id

/-- Use Klein coordinates on the triangle, including its collapsed edge.
Use the square coordinates on a trapezoid. -/
private theorem extension_factor (s : Piece) {U : Plane → ℝ}
    {tr dtr : Fin 3 → ℝ → ℝ} (hU : ContDiff ℝ 1 U)
    (ht : ∀ j, ContDiff ℝ 1 (tr j)) :
    ∃ F : Plane → ℝ, ContDiff ℝ 1 F ∧
      ∀ x, (extension U tr dtr s x).1 = F (piecePoint s x) := by
  obtain ⟨a, b, _, h⟩ := bolza.charts
  have hp (q : Piece) (x : Plane) :
      LengthMap.Program.Z LengthMap.Program.ref q x = rot a b (bolza.Z q x) := by
    rw [← bolza_len]
    exact (h q x).2.2
  cases s with
  | none =>
    exact ⟨U ∘ rot a b, hU.comp (rot_smooth a b), fun x => by
      simp only [extension, polynomialJet, hp, piecePoint, Function.comp_apply]⟩
  | some j =>
    let V : Plane → ℝ := U ∘ rot a b ∘ bolza.Z (some j)
    have hV : ContDiff ℝ 1 V := hU.comp ((rot_smooth a b).comp (bolza.Z_contDiff (some j)))
    refine ⟨fun x => V x + (1 - x.2) ^ 3 * (tr j x.1 - V (x.1, 0)), ?_, ?_⟩
    · have htr := ht j
      fun_prop
    · intro x
      simp only [extension, polynomialJet, hp, piecePoint, id, V, Function.comp_apply]

private theorem basis_factor (s : Piece) (k : Basis) :
    ∃ F : Plane → ℝ, ContDiff ℝ 1 F ∧
      ∀ x, (basisJet s x k).1 = F (piecePoint s x) := by
  have hP : ContDiff ℝ 1 P := by unfold P; fun_prop
  have hQ : ContDiff ℝ 1 TrialRows.Q := by unfold TrialRows.Q; fun_prop
  have hT : ContDiff ℝ 1 T := by unfold T; fun_prop
  have hS : ContDiff ℝ 1 seamFactor := by
    unfold seamFactor
    apply contDiff_prod
    intro i _
    unfold dot
    fun_prop
  have trace_smooth (i : Fin 3) {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (j : Fin 3) :
      ContDiff ℝ 1 (cuffData i f j) := by
    by_cases h : i = j
    · have he : cuffData i f j = f := funext fun _ => ite_eq_left h
      rwa [he]
    · have he : cuffData i f j = fun _ : ℝ => (0 : ℝ) := funext fun _ => ite_eq_right h
      rw [he]
      exact contDiff_const
  have hφ (i : Fin 3) :
      ∃ F : Plane → ℝ, ContDiff ℝ 1 F ∧ ∀ x, (φ i s x).1 = F (piecePoint s x) :=
    extension_factor s (hP.comp (rotate_smooth i)) (trace_smooth i contDiff_const)
  cases k with
  | inl i =>
    by_cases h : i.val < 2
    · by_cases h0 : i.val = 0
      · obtain ⟨F, hF, eF⟩ := hφ (1 : Fin 3)
        obtain ⟨G, hG, eG⟩ := hφ (2 : Fin 3)
        refine ⟨fun p => (1 / 2) * (F p - G p), contDiff_const.mul (hF.sub hG), fun x => ?_⟩
        simp [basisJet, h0, eF, eG, Prod.smul_fst, smul_eq_mul]
      · obtain ⟨F, hF, eF⟩ := hφ (0 : Fin 3)
        obtain ⟨G, hG, eG⟩ := hφ (1 : Fin 3)
        obtain ⟨J, hJ, eJ⟩ := hφ (2 : Fin 3)
        refine ⟨fun p => (1 / 4) * (2 * F p - G p - J p),
          contDiff_const.mul (((contDiff_const.mul hF).sub hG).sub hJ), fun x => ?_⟩
        simp only [basisJet, dite_eq_left h, ite_eq_right h0, Prod.smul_fst,
          Prod.fst_sub, smul_eq_mul, eF, eG, eJ]
    · let j : Fin 3 := ⟨i.val - 2, by have hi := i.isLt; omega⟩
      have hcos : ContDiff ℝ 1 (fun r : ℝ => Real.cos (Real.pi * r)) := by fun_prop
      simpa only [basisJet, dite_eq_right h, evenMode, j] using
        (extension_factor s (hQ.comp (rotate_smooth j)) (trace_smooth j hcos)
          (dtr := cuffData j fun r => -Real.pi * Real.sin (Real.pi * r)))
  | inr i =>
    have hsin : ContDiff ℝ 1 (fun r : ℝ => Real.sin (Real.pi * r)) := by fun_prop
    obtain ⟨F, hF, eF⟩ := extension_factor s (hS.mul (hT.comp (rotate_smooth i)))
      (trace_smooth i hsin) (dtr := cuffData i fun r => Real.pi * Real.cos (Real.pi * r))
    refine ⟨fun p => (1 / 4) * F p, contDiff_const.mul hF, fun x => ?_⟩
    simpa only [basisJet, oddMode, Prod.smul_fst, smul_eq_mul, Function.comp_apply] using congrArg (fun r : ℝ => (1 / 4) * r) (eF x)

/-- The exact scalar trial satisfies the projected Lipschitz estimates
used in the reference assembly. -/
theorem piece_bound (u : Triple) (z : Trial) (b : Bool) (s : Piece) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ closedSq, ∀ y ∈ closedSq,
      dist (value u z b s x) (value u z b s y) ≤ C * dist (bolza.Z s x) (bolza.Z s y) := by
  choose F hF eF using basis_factor s
  let W (p : Plane) : ℝ :=
    (∑ i : Fin 5, trialColumn u z (.inl i) * F (.inl i) p) +
      sheetSign b * ∑ i : Fin 3, trialColumn u z (.inr i) * F (.inr i) p
  have hW : ContDiff ℝ 1 W := by
    unfold W
    exact (ContDiff.sum fun i _ => contDiff_const.mul (hF (.inl i))).add
      (contDiff_const.mul (ContDiff.sum fun i _ => contDiff_const.mul (hF (.inr i))))
  have eqv (x : Plane) : value u z b s x = W (piecePoint s x) := by
    simp only [value, eF, W]
  cases s with
  | none =>
    obtain ⟨C, hC, hbound⟩ :=
      lip_of_contDiffAt bolza.hexagon_compact bolza.hexagon_convex (fun _ _ => hW.contDiffAt)
    refine ⟨C, hC, fun x hx y hy => ?_⟩
    rw [eqv x, eqv y]
    simpa only [piecePoint, dist_eq_norm] using
      hbound (bolza.Z none x) (bolza.Z_mem none hx) (bolza.Z none y) (bolza.Z_mem none hy)
  | some j =>
    apply ReferenceLipschitz.trap_bound u z b j
    have he : value u z b (some j) = W := funext eqv
    rw [he]
    exact fun _ _ => hW.contDiffAt

/-- The exact KY reference trial on the native folded pants is Lipschitz. -/
theorem exists_reference_lipschitz (u : Triple) (z : Trial) :
    ∃ (f : HyperbolicPants.Gluing.Pants bolza.native → ℝ) (C : ℝ≥0),
      Pullback.Reference u z f ∧ LipschitzWith C f :=
  ReferenceLipschitz.exists_reference_lipschitz_of_pieces u z (piece_bound u z)

end Bolza.PaperSkeleton.IntegratedChart.TrialPhysical.ReferenceSmooth

#print axioms Bolza.PaperSkeleton.IntegratedChart.TrialPhysical.ReferenceSmooth.piece_bound
#print axioms Bolza.PaperSkeleton.IntegratedChart.TrialPhysical.ReferenceSmooth.exists_reference_lipschitz
