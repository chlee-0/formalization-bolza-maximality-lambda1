/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.IntegratedChart.TrialTaylor.NodeIdentity
import Bolza.PaperSkeleton.IntegratedChart.TrialTaylor.PackedResidual

/-! The checked row sums and residuals evaluate the same physical trial rule. -/

set_option autoImplicit false

namespace Bolza.PaperSkeleton.IntegratedChart.TrialTaylor.PhysicalEvaluation

open LengthMap (HalfLengths)
open LengthTaylor
open Compare (Dat4)

/-- Turn checked row runs on the four enclosed node tables into the entry
bounds and error-sum bound for the physical rule. -/
theorem evaluatedBlock_of_tables
    {n : ℕ} {nd wg : Fin n → ℝ} (H : HalfLengths)
    (hn : ∀ i, nd i ∈ Set.Icc (-1 : ℝ) 1)
    {ξ : Fin 3 → ℝ} (hξ : ∀ i, |ξ i| ≤ 1)
    {c : Fin 3 → ℤ} {rd : ℤ} (hl : ∀ i, Ne (c i) rd (ξ i) (H.len i))
    (hLen : ∀ i, |H.len i| ≤ 4)
    {L : Bl} {iD y0 y1 y2 t0 t1 t2 : Mo}
    {tT0 tT1 tT2 : List (ℤ × List Nt)} {gT : List (List Nt)}
    {S0 S1 S2 Sg : List Ac} {D : Dat4}
    (hT0 : TabT tT0 (LengthMap.Reduced.nT nd wg 0))
    (hT1 : TabT tT1 (LengthMap.Reduced.nT nd wg 1))
    (hT2 : TabT tT2 (LengthMap.Reduced.nT nd wg 2))
    (hG : TabG gT (LengthMap.Reduced.nG nd wg))
    (hPre : pre 5 (c 0) (c 1) (c 2) rd
      (fun L' iD' y' t' => bif eqMs L'.l L.l then
        eqMs [iD', y'.1, y'.2.1, y'.2.2, t'.1, t'.2.1, t'.2.2]
          [iD, y0, y1, y2, t0, t1, t2] else false) = true)
    (hRun0 : TrC4 0 (c 0) rd L y0 t0 tT0 S0)
    (hRun1 : TrC4 1 (c 1) rd L y1 t1 tT1 S1)
    (hRun2 : TrC4 2 (c 2) rd L y2 t2 tT2 S2)
    (hRunG : TgC4 L iD y0 y1 y2 gT Sg)
    (hCheck : PackedResidual.checkEntries D (sumAc (S0 ++ (S1 ++ (S2 ++ Sg)))) = true) :
    Rule.EvaluatedBlock D ξ (sumAc (S0 ++ (S1 ++ (S2 ++ Sg)))).U (Rule.nodes nd wg H) := by
  have hSums := trial_sums (tR := LengthMap.Reduced.nT nd wg)
    (gR := LengthMap.Reduced.nG nd wg) hξ hl hLen hT0 hT1 hT2 hG hPre hRun0 hRun1 hRun2 hRunG
  rw [← LengthMap.Reduced.trial_nodes_eq wg H hn]
  exact PackedResidual.evaluatedBlock_of_res hξ hSums hCheck

end Bolza.PaperSkeleton.IntegratedChart.TrialTaylor.PhysicalEvaluation

#print axioms Bolza.PaperSkeleton.IntegratedChart.TrialTaylor.PhysicalEvaluation.evaluatedBlock_of_tables
