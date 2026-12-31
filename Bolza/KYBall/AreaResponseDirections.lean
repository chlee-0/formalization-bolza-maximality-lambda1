/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.HarmonicPointwise
import Bolza.KYBall.AreaResponseVariancePointwise
import Bolza.KYBall.Budgets

noncomputable section

namespace Bolza.KYBall.AreaResponseDirections

open GluedCurve WPNativeBolzaEvaluation
open AreaResponseVariancePointwise

private theorem selected_eq (G : Geometry) (i : Fin 3) :
    HarmonicBasis.selected G i = Inputs.mu G i := by
  rw [Inputs.mu_eq_nativeMu]
  rfl

/-- KY's native harmonic direction expressed using the interface basis. -/
theorem native_expansion (G : Geometry) (x y : Fin 3 → ℝ) (p : Space) :
    T3NativeFullEnergy.nativeMu G x y p =
      combine (fun i => Inputs.mu G i p) x + Complex.I * combine (fun i => Inputs.mu G i p) y := by
  rw [T3NativeFullEnergy.nativeMu_field]
  simpa only [HarmonicDirection.direction, HarmonicBasis.directionCoefficient, selected_eq, combine] using
    HarmonicDirection.selected_direction G x y p

/-- The K2 Gram law in the literal K6 coefficient and round-coordinate readouts. -/
theorem gram (G : Geometry) (p : Space) :
    Gram (fun i => Inputs.mu G i p) (Budgets.round p) := by
  intro i j
  simpa only [HarmonicBasis.S, HarmonicChart.n, HarmonicCoordinates.delta, selected_eq, Budgets.round]
    using HarmonicPointwise.gram G p i j

end Bolza.KYBall.AreaResponseDirections
