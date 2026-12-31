/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.KYNativeZQ1Integral
import Bolza.KYBall.KYNativeZQ1Normalization
import Bolza.KYBall.KYNativeInputsClose

/-! The ordered Q1 bound on the same positively normalized trial. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

namespace Bolza.KYBall.KYNativeZQ1Bound

open GluedCurve MeasureTheory Set
open WPNativeBolzaEvaluation (Geometry S_B)
open MarkedFrameTypes (markedGeometry)
open R2EOctagonBelyiSide.NormalizedMap (Normalization octagonQuotient)
open R2FMetricTransport.Base (BiholomorphicComparison)
open NativeMarkedClosedChamber (CenterMark MidpointMark)
open NativeMarkedTrialC1 (trial)
open Bolza.Ac0060KyNineIntegrands.Native (rawScale)
open ThinPartVertexGaussTensor (tensorIntegral)

theorem mixed_of_sums (G : Geometry) (A : ThinPartAmbientL2.Cover G.group G.disjoint)
    (hS : S_B) {N : Normalization}
    (F : BiholomorphicComparison (octagonQuotient N)) (hc₀ : CenterMark F) (hm₀ : MidpointMark F) :
    KYNativeInputsClose.MixedRow G A F hc₀ hm₀ := by
  intro e hCoord H hH he c ζ₀ hζ₀ hStart hScale hSums hCap u hu a ha₀ hUnit ha i
  have hc := KYNativeZNineSums.three_le hScale
  have hGerm := KYNativeZInverseSquare.on_square G F e c he H hH hζ₀ hStart
  let mass := tensorIntegral (KYNativeZMassSum.massIntegrand c) 0 1 0 1
  have hMass := KYNativeZMassEndpoint.component_mass_tolerance_certified G F e H hH hc₀ hm₀ he 0
  rw [KYNativeZMassNative.component_integral G F e H hH hc he hζ₀ hStart
    (KYNativeZMassContinuity.continuousOn_mass hc) 0] at hMass
  have hPos : 0 < mass := by
    change |mass - 2.796507| ≤ 0.0000500272 at hMass
    linarith only [(abs_le.mp hMass).1]
  have hMassEq : (Real.sqrt mass) ^ 2 = mass := Real.sq_sqrt hPos.le
  have hn : 0 < rawScale G c :=
    inv_pos.mpr (mul_pos (by linarith only [hc]) (inv_pos.mpr (T3NativeWPUnits.scale_pos G)))
  have hRows := KYNativeZNineClose.row_inequalities hSums
    (KYNativeZNineRowInputs.inputs_of_scale hScale) (Real.sqrt_pos.2 hPos) hn
    (by rw [hMassEq]; exact hMass) (KYNativeZN2CheckedSum.rawScale_tolerance G hS F e hScale hGerm)
  exact KYNativeZQ1Normalization.normalized_entry_bound G A (Inputs.mu G i) (by norm_num)
    (IntegralRegularity.mu_measurable G i).aestronglyMeasurable
    (BoundCertificate.Beltrami.axis_cap G i hCap)
    (fun j p => trial G F hc₀ hm₀ (j + 1) p)
    (fun j => NativeMarkedTrialAdmission.contMDiff_trial G F hc₀ hm₀ (j + 1)) ha ha₀
    (Real.sqrt_pos.2 hPos) hn
    (KYNativeZValueRowsNative.scale_eq G F hc₀ hm₀ e hCoord H hH he hc hζ₀ hStart hUnit hMassEq)
    i (u i) (KYNativeZQ1Integral.ordered_entry G A F hc₀ hm₀ e hCoord H hH hc he hζ₀ hStart hCap u hu i)
    hRows.2.2.2.2.2.2

/-- All signed bounds on the marked frame from the checked sums. -/
theorem inputs_of_checked_sums
    (A : ThinPartAmbientL2.Cover markedGeometry.group markedGeometry.disjoint)
    (hS : S_B) {N : Normalization}
    (F : BiholomorphicComparison (octagonQuotient N)) (hc₀ : CenterMark F) (hm₀ : MidpointMark F)
    (hSums : ∀ c, KYNativeZNineSums.Scale c → KYNativeZNineClose.SevenSums c) :
    Inputs.KYInputs markedGeometry A :=
  KYNativeInputsClose.bounds_of_sums A hS F hc₀ hm₀ hSums (mixed_of_sums markedGeometry A hS F hc₀ hm₀)

/-- Qualitative decrease at the actual Bolza eigenvalue with the supplied
marked family and checked sums. -/
theorem lqual_of_checked_sums
    (A : ThinPartAmbientL2.Cover markedGeometry.group markedGeometry.disjoint)
    (hS : S_B) {N : Normalization}
    (F : BiholomorphicComparison (octagonQuotient N)) (hc₀ : CenterMark F) (hm₀ : MidpointMark F)
    (hSums : ∀ c, KYNativeZNineSums.Scale c → KYNativeZNineClose.SevenSums c)
    (hFamily : ∃ R : ℝ, 0 < R ∧ LocalMaxTopComponents.FamilyRealization markedGeometry hS R) :
    LocalMaxTop.LQual markedGeometry A hS :=
  KYNativeInputsClose.lqual_of_sums A hS F hc₀ hm₀ hSums
    (mixed_of_sums markedGeometry A hS F hc₀ hm₀) hFamily

end Bolza.KYBall.KYNativeZQ1Bound

#print axioms Bolza.KYBall.KYNativeZQ1Bound.mixed_of_sums

#print axioms Bolza.KYBall.KYNativeZQ1Bound.inputs_of_checked_sums
#print axioms Bolza.KYBall.KYNativeZQ1Bound.lqual_of_checked_sums
