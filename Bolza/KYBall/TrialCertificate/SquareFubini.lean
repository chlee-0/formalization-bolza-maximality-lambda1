/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.TrialCertificate.ChartIntegrands
import Bolza.KYBall.TrialCertificate.SquareChart
import Mathlib.MeasureTheory.Integral.Prod

/-! Match the open-square substitution with the iterated integral used by
the literal raw5 checker. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.KYBall.TrialCertificate.SquareFubini

open Set MeasureTheory

local notation "Plane" => ThinPartFermi.Plane
local notation "T" => ThinPartRealModel.coordinates '' ThinPartChamberTopology.domain

theorem square_integral_eq_iterated (f : Plane → ℝ)
    (hf : IntegrableOn f SquareChart.square) :
    (∫ x in SquareChart.square, f x) =
      ChartIntegrands.squareIntegral (fun r t => f (r, t)) := by
  change (∫ x in Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1, f x ∂((volume : Measure ℝ).prod volume)) = _
  rw [setIntegral_prod (μ := (volume : Measure ℝ)) (ν := volume) f hf]
  simp only [ChartIntegrands.squareIntegral, intervalIntegral.integral_of_le
    (show (0 : ℝ) ≤ 1 from zero_le_one), integral_Ioc_eq_integral_Ioo]

/-- The first-sheet integral in planar coordinates equals the positive
Jacobian-weighted iterated integral of the same integrable density. -/
theorem planar_integral_eq_iterated (f : Plane → ℝ) (hf : IntegrableOn f T) :
    (∫ z in T, f z) = ChartIntegrands.squareIntegral (fun r t =>
      SquareChart.jacobian (r, t) * f (SquareChart.point (r, t))) :=
  (SquareChart.integral_substitution f).trans
    (square_integral_eq_iterated _ ((SquareChart.integrable_substitution f).mp hf))

end Bolza.KYBall.TrialCertificate.SquareFubini
