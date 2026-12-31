/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.IntegratedChart.NativeLiftChart
import Bolza.PaperSkeleton.KYGlobal.NativeTops

/-! The native energy-to-marking lift at the fixed KY chart. The initial
marking proof is the one used in the octagon comparison endpoint. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.KYGlobal.NativeLiftReadout

open Model Reference HarmonicModel MeasureTheory
open MarkedWitness (witness)
open NativeTops (bolzaPoint chart)
open ThetaChart.NativeMarkedReadout (CoverMarking coverMarking_of_realized)
open ThetaChart.MarkingReplacement (Fibres)
open ThetaChart.ProjectiveDeckCovariance (coeff)
open WPNativeBeltramiDifferential (realDet)
open WPNativeQuadraticPullback (upperExpression)
open ThinPartNativeDirichlet (cell)
open IntegratedChart.CalibrationSum (distortion)
open scoped Topology UpperHalfPlane

local notation "Field" => WPNativeBeltramiComplex.fields witness.geometry.rho

/-- Every field in the native KY ball has an initial cover marking. -/
theorem exists_native_marking {F : Field} (hF : wpNorm witness F ≤ 3 / 10) :
    ∃ (X : GenusTwo) (U₀ : ℍ ≃ₜ ℍ), CoverMarking witness F X U₀ := by
  by_cases hZero : F = 0
  · subst F
    exact ⟨bolzaPoint, Homeomorph.refl ℍ,
      ThetaChart.ClassicalMarkedReadout.coverMarking_zero witness LocalQualitative.bolza_genus⟩
  · obtain ⟨M, U₀, hLift⟩ := NativeTops.exists_marked_member (NativeTops.wpNorm_pos hZero) hF
    exact ⟨NativeTops.point M, U₀, coverMarking_of_realized witness M _ _ U₀ hLift⟩

/-- A lift whose actual native distortion energy is below `0.09`
lands in the fixed KY chart of radius `0.30`. -/
theorem exists_chart_member_of_lift (o : ℍ)
    {Y : GenusTwo} {U : ℍ ≃ₜ ℍ} (hU : Fibres (surface witness) Y.val U)
    (hLip : ∀ z : ℍ, ∃ C, ∃ s ∈ 𝓝 (z : ℂ), LipschitzOnWith C (upperExpression U) s)
    (hp : ∀ᵐ z : ℂ, 0 < z.im → 0 < realDet (fderiv ℝ (upperExpression U) z))
    {k : ℝ} (hk0 : 0 < k) (hk : k < 1) (hb : ∀ᵐ z : ℂ, ‖coeff U z‖ ≤ k)
    (hE : ∫ z in cell witness.geometry.group o, distortion (coeff U) z < 0.09) :
    ∃ F : Field, wpNorm witness F < 3 / 10 ∧
      wpNorm witness F ^ 2 ≤ ∫ z in cell witness.geometry.group o, distortion (coeff U) z ∧
      OrientedIsometric Y.val (chart.member F).val := by
  obtain ⟨F, V, hF, hBound, hV⟩ := IntegratedChart.NativeLiftChart.exists_coverMarking witness o
    (fun _ h => exists_native_marking (h.le.trans (by norm_num))) hU hLip hp hk0 hk hb hE
  have hF' : wpNorm witness F < 3 / 10 := hF.trans_le (by norm_num)
  exact ⟨F, hF', hBound, NativeTops.member_of_marking hF'.le hV⟩

end Bolza.PaperSkeleton.KYGlobal.NativeLiftReadout

#print axioms Bolza.PaperSkeleton.KYGlobal.NativeLiftReadout.exists_native_marking
#print axioms Bolza.PaperSkeleton.KYGlobal.NativeLiftReadout.exists_chart_member_of_lift
