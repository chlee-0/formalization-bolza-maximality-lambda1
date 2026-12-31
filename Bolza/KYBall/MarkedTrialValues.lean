/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.NativeMarkedTrialUpper

/-! `NativeMarkedTrialUpper.exists_trial_bounds_of_cross` with one more conclusion: the values of the three columns are the marked trial.
The parity theorem `NativeMarkedTrialAntipodal.marked_value_odd` needs these values. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Bolza.KYBall.MarkedTrialValues

open GluedCurve MeasureTheory
open scoped InnerProductSpace
open WPNativeBolzaEvaluation (Geometry)
open R2EOctagonBelyiSide.NormalizedMap (Normalization octagonQuotient)
open R2FMetricTransport.Base (BiholomorphicComparison)
open NativeMarkedClosedChamber (CenterMark MidpointMark)
open NativeMarkedTrialFrameResidual (literalColumn closedFold_ae_eq_open)
open KleinResidualWedgeMoments (wedge)
open KleinOctagonSquare (chi)
open KleinResidualSideLoad (sideLoad)
open KleinResidualSideMass (sidePolynomial)
open OctagonTrialCoordinates (inradiusSq inradiusSq_pos)

variable (G : Geometry) (A : ThinPartAmbientL2.Cover G.group G.disjoint)

set_option maxHeartbeats 1200000 in
theorem exists_trial_values {N : Normalization} (F : BiholomorphicComparison (octagonQuotient N))
    (hc : CenterMark F) (hm : MidpointMark F)
    (hsign : (∫ p in wedge chi, sideLoad 3.83888726 p * sidePolynomial p) ≤ 0) :
    ∃ u : Fin 3 → Reference.H1 G A,
      (∀ i, (Reference.value G A (u i) : Space → ℝ) =ᵐ[BolzaSpectralInput.nativeVolume G] NativeMarkedTrialC1.trial G F hc hm i) ∧
      NativeRotationSector.RhoCovariant G A u ∧
      ∀ i, 0 < ‖Reference.value G A (u i)‖ ^ 2 ∧
        Reference.energy G A (u i) (u i) ≤ 3.83888726 * ‖Reference.value G A (u i)‖ ^ 2 := by
  obtain ⟨e, _, he, H, hH⟩ := OctagonFirstSheetFromMarks.exists_developing_homeomorph G F hc hm
  obtain ⟨u, hu⟩ := NativeMarkedTrialAdmission.exists_trial_h1 G F hc hm A
  obtain ⟨L, hL⟩ := NativeMarkedTrialLoad.exists_load G H literalColumn
  have hv (j : Fin 3) := (hu j).trans ((closedFold_ae_eq_open G F hc hm e he H hH).mono
    (fun _ h => congrFun h j))
  have hχ : 0 < chi := by
    unfold chi
    exact sub_pos.mpr ((Real.lt_sqrt (by norm_num)).mpr (by norm_num))
  refine ⟨u, hu, NativeMarkedTrialSector.covariant G A F hc hm u hu, fun i => ⟨?_, ?_⟩⟩
  · rw [NativeKleinWedgePolarization.marked_mass_norm F e H hH (fun j => Reference.value G A (u j)) literalColumn hv i]
    exact mul_pos (by norm_num) (mul_pos inradiusSq_pos (KleinResidualWedgeMassPos.wedge_mass_pos hχ))
  · have hWeak := NativeMarkedTrialGlobalWeak.weak_of_marked_trial G A F hc hm e he H hH
      i (u i) (L i) (hu i) (hL i) (u i)
    have hPair := NativeKleinWedgePolarization.marked_inner F e H hH
      (fun j => Reference.value G A (u j)) L literalColumn hv hL i 3.83888726
    have hCross : inner ℝ (L i - (3.83888726 : ℝ) • Reference.value G A (u i)) (Reference.value G A (u i)) ≤ 0 := by
      rw [hPair]
      exact mul_nonpos_of_nonneg_of_nonpos (by norm_num)
        (mul_nonpos_of_nonneg_of_nonpos inradiusSq_pos.le hsign)
    rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, ← hWeak] at hCross
    exact sub_nonpos.mp hCross

end Bolza.KYBall.MarkedTrialValues

#print axioms Bolza.KYBall.MarkedTrialValues.exists_trial_values
