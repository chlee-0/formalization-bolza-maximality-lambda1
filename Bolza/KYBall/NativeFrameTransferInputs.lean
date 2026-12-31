/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.NativeEigenFrame
import Bolza.KYBall.Inputs

/-! Pointwise inputs for transferring the literal trial estimates. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.KYBall.NativeFrameTransferInputs

open GluedCurve MeasureTheory
open WPNativeBolzaEvaluation (Geometry)
open scoped ContDiff BigOperators

variable {G : Geometry} {A : ThinPartAmbientL2.Cover G.group G.disjoint}

/-- The continuous representatives in the eigenframe estimate agree with
the smooth columns of the frame used for the trial transfer. -/
theorem frame_sum_sq_bound (P : Inputs.Frame G A)
    (hOdd : NativeEigenMaximum.AntipodalOddOnFirst G A) (p : Space) :
    Inputs.F P p ≤ 3 / (2 * Real.pi) ∧ Inputs.F P p < 1 / 2 := by
  let v (i : Fin 3) := Reference.value G A (Reference.lift G A (P.phi i) (P.smooth i))
  have hEig (i : Fin 3) : v i ∈ BolzaSpectralInput.eigenspace G A := by
    rw [← P.span_eq]
    exact Submodule.subset_span ⟨i, rfl⟩
  obtain ⟨Φ, hCont, hAE, hBound⟩ := NativeEigenFrame.frame_bound G A hOdd P.ortho hEig
  have hVal (i : Fin 3) : (v i : Space → ℝ) =ᵐ[BolzaSpectralInput.nativeVolume G] P.phi i :=
    T3AxialBaseline.liftSmooth_ae G A (P.phi i) (P.smooth i)
  have hEq (i : Fin 3) : P.phi i = Φ i :=
    FirstEigenRepresentative.eq_of_ae_eq G (P.smooth i).continuous (hCont i)
      ((hVal i).symm.trans (hAE i).symm)
  have hF : Inputs.F P p = ∑ i, Φ i p ^ 2 := by
    unfold Inputs.F
    exact Finset.sum_congr rfl fun i _ => by rw [hEq i]
  rw [hF]
  exact hBound p

/-- A supremum error for continuous columns gives the pointwise error on
the whole native surface. -/
theorem pointwise_error_of_sup (P : Inputs.Frame G A) (i : Fin 3)
    {t : Space → ℝ} (ht : Continuous t) {ε : ℝ}
    (hSup : sSup (Set.range fun p => |t p - P.phi i p|) < ε) (p : Space) :
    |P.phi i p - t p| < ε := by
  letI : CompactSpace Space := CurveTopology.compact_space
  have hCont : Continuous (fun q => |t q - P.phi i q|) :=
    (ht.sub (P.smooth i).continuous).abs
  rw [abs_sub_comm]
  exact (le_csSup (isCompact_range hCont).bddAbove ⟨p, rfl⟩).trans_lt hSup

end Bolza.KYBall.NativeFrameTransferInputs

#print axioms Bolza.KYBall.NativeFrameTransferInputs.frame_sum_sq_bound
#print axioms Bolza.KYBall.NativeFrameTransferInputs.pointwise_error_of_sup
