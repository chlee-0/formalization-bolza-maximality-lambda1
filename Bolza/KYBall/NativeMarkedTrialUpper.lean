/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.NativeKleinWedgePolarization
import Bolza.KYBall.KleinResidualLoadTrialBound
import Bolza.KYBall.NativeMarkedTrialGlobalWeak
import Bolza.KYBall.NativeMarkedTrialSector
import Bolza.KYBall.OctagonMarkedDeveloping
import Bolza.KYBall.AreaResponseCurvatureEnergy

/-! Apply the native Rayleigh inequality to a marked octagon column.
The sharp upper bound takes only the sign of the wedge cross moment. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Bolza.KYBall.NativeMarkedTrialUpper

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

local notation "μ" => BolzaSpectralInput.nativeVolume G
local notation "val" => Reference.value G A
local notation "z" => (3.83888726 : ℝ)

/-- A unit trial with the checked native residual has energy below four
regardless of the sign of its pairing with the residual. -/
theorem energy_le_four (u : Reference.H1 G A) (r : Lp ℝ 2 μ)
    (hu : Reference.mass G A u u = 1) (hr : ‖r‖ ^ 2 ≤ (23 / 10 ^ 16 : ℝ))
    (hweak : ∀ t, Reference.energy G A u t - z * Reference.mass G A u t = inner ℝ r (val t)) :
    Reference.energy G A u u ≤ 4 := by
  have hnorm : ‖val u‖ = 1 := by
    change inner ℝ (val u) (val u) = 1 at hu
    rw [real_inner_self_eq_norm_sq] at hu
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa only [one_pow] using hu)
  have hsmall : ‖r‖ ≤ (48 / 1000000000 : ℝ) :=
    (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp (hr.trans (by norm_num))
  have hPair := real_inner_le_norm r (val u)
  rw [hnorm, mul_one] at hPair
  have h := hweak u
  rw [hu, mul_one] at h
  linarith only [h, hPair, hsmall]

set_option maxHeartbeats 1200000 in
/-- The signed wedge supplies the native mass and energy bounds for each
column of the full marked rotation trial on the same reference geometry. -/
theorem exists_trial_bounds_of_cross {N : Normalization} (F : BiholomorphicComparison (octagonQuotient N))
    (hc : CenterMark F) (hm : MidpointMark F)
    (hsign : (∫ p in wedge chi, sideLoad z p * sidePolynomial p) ≤ 0) :
    ∃ u : Fin 3 → Reference.H1 G A,
      NativeRotationSector.RhoCovariant G A u ∧
      ∀ i, 0 < ‖val (u i)‖ ^ 2 ∧ Reference.energy G A (u i) (u i) ≤ z * ‖val (u i)‖ ^ 2 := by
  obtain ⟨e, _, he, H, hH⟩ := OctagonFirstSheetFromMarks.exists_developing_homeomorph G F hc hm
  obtain ⟨u, hu⟩ := NativeMarkedTrialAdmission.exists_trial_h1 G F hc hm A
  obtain ⟨L, hL⟩ := NativeMarkedTrialLoad.exists_load G H literalColumn
  have hv (j : Fin 3) := (hu j).trans ((closedFold_ae_eq_open G F hc hm e he H hH).mono
    (fun _ h => congrFun h j))
  have hχ : 0 < chi := by
    unfold chi
    exact sub_pos.mpr ((Real.lt_sqrt (by norm_num)).mpr (by norm_num))
  refine ⟨u, NativeMarkedTrialSector.covariant G A F hc hm u hu, fun i => ⟨?_, ?_⟩⟩
  · rw [NativeKleinWedgePolarization.marked_mass_norm F e H hH (fun j => val (u j)) literalColumn hv i]
    exact mul_pos (by norm_num) (mul_pos inradiusSq_pos (KleinResidualWedgeMassPos.wedge_mass_pos hχ))
  · have hWeak := NativeMarkedTrialGlobalWeak.weak_of_marked_trial G A F hc hm e he H hH
      i (u i) (L i) (hu i) (hL i) (u i)
    have hPair := NativeKleinWedgePolarization.marked_inner F e H hH
      (fun j => val (u j)) L literalColumn hv hL i z
    have hCross : inner ℝ (L i - z • val (u i)) (val (u i)) ≤ 0 := by
      rw [hPair]
      exact mul_nonpos_of_nonneg_of_nonpos (by norm_num)
        (mul_nonpos_of_nonneg_of_nonpos inradiusSq_pos.le hsign)
    rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, ← hWeak] at hCross
    exact sub_nonpos.mp hCross

theorem first_upper_of_cross {N : Normalization} (F : BiholomorphicComparison (octagonQuotient N))
    (hc : CenterMark F) (hm : MidpointMark F)
    (hsign : (∫ p in wedge chi, sideLoad z p * sidePolynomial p) ≤ 0) :
    BolzaSpectralInput.lambdaB G A ≤ z := by
  obtain ⟨u, hCovariant, hBounds⟩ := exists_trial_bounds_of_cross G A F hc hm hsign
  have hMean := NativeRotationSector.covariant_integral_zero G A u hCovariant 0
  have hRay := AreaResponseCurvatureEnergy.rayleigh (G := G) (A := A) (u 0) hMean
  by_contra! h
  exact (mul_lt_mul_of_pos_right h (hBounds 0).1).not_ge (hRay.trans (hBounds 0).2)

/-- Choose the proved axis comparison on the fixed Bolza curve. -/
theorem first_upper_of_wedge
    (hsign : (∫ p in wedge chi, sideLoad z p * sidePolynomial p) ≤ 0) :
    BolzaSpectralInput.lambdaB G A ≤ z := by
  obtain ⟨N⟩ := OctagonMarkedDeveloping.normalization_nonempty
  obtain ⟨F, hc, hm⟩ := OctagonMarkedDeveloping.exists_axis_comparison N
  exact first_upper_of_cross G A F hc hm hsign

/-- The certified signed wedge bounds the actual first Bolza eigenvalue. -/
theorem first_upper : BolzaSpectralInput.lambdaB G A ≤ z :=
  first_upper_of_wedge G A KleinResidualLoadTrialBound.wedge_cross_nonpos

/-- The checked signed moment gives all three nonzero marked trial
columns strictly below the counted-spectrum cutoff. -/
theorem exists_low_marked_trial :
    ∃ u : Fin 3 → Reference.H1 G A,
      NativeRotationSector.RhoCovariant G A u ∧
      ∀ i, 0 < ‖val (u i)‖ ^ 2 ∧
        Reference.energy G A (u i) (u i) < BolzaSpectralInput.cutoff * ‖val (u i)‖ ^ 2 := by
  obtain ⟨N⟩ := OctagonMarkedDeveloping.normalization_nonempty
  obtain ⟨F, hc, hm⟩ := OctagonMarkedDeveloping.exists_axis_comparison N
  obtain ⟨u, hCovariant, hBounds⟩ := exists_trial_bounds_of_cross G A F hc hm
    KleinResidualLoadTrialBound.wedge_cross_nonpos
  have hCutoff : z < BolzaSpectralInput.cutoff := by norm_num [BolzaSpectralInput.cutoff]
  exact ⟨u, hCovariant, fun i => ⟨(hBounds i).1,
    (hBounds i).2.trans_lt (mul_lt_mul_of_pos_right hCutoff (hBounds i).1)⟩⟩

end Bolza.KYBall.NativeMarkedTrialUpper

#print axioms Bolza.KYBall.NativeMarkedTrialUpper.energy_le_four
#print axioms Bolza.KYBall.NativeMarkedTrialUpper.first_upper_of_cross
#print axioms Bolza.KYBall.NativeMarkedTrialUpper.first_upper_of_wedge
#print axioms Bolza.KYBall.NativeMarkedTrialUpper.first_upper

set_option pp.fullNames true in
#print axioms Bolza.KYBall.NativeMarkedTrialUpper.exists_trial_bounds_of_cross

set_option pp.fullNames true in
#print axioms Bolza.KYBall.NativeMarkedTrialUpper.exists_low_marked_trial
