/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.IntegralAlternatingWeight
import Bolza.KYBall.JoinEnergyWeightParity
import Bolza.KYBall.MassFields

noncomputable section

namespace Bolza.KYBall.IntegralAlternatingMass

open GluedCurve MeasureTheory WPNativeBolzaEvaluation
open IntegralMixedTransport
open scoped BigOperators Manifold ContDiff

attribute [local instance] T3AxialBaseline.sourcePseudoMetric
  T3AxialBaseline.sourceCharts T3AxialBaseline.sourceManifold

variable {G : Geometry} {A : ThinPartAmbientL2.Cover G.group G.disjoint}

local notation "μ" => BolzaSpectralInput.nativeVolume G

private def factor (P : Inputs.Frame G A) (i : Fin 3) (p : Space) : ℝ :=
  -2 * (P.phi i p * Inputs.Z P i p)

private theorem half_difference (a b c : ℝ) (h : b - c = -(a - c)) :
    (a - b) / 2 = a - c := by
  linarith only [h]

private theorem weight_eq (A : ThinPartAmbientL2.Cover G.group G.disjoint) (x y : Budgets.Triple) :
    MassFields.wMinus G x y =ᵐ[μ] EnergySymmetry.wMinus G x y := by
  obtain ⟨_, ch, _, _, _, hMap, _, _, hu, hv⟩ := AntipodalChange.antipodal_change G A
  have hA (p : Space) : ch.map p = Antipodal.antipodal p := hMap p
  obtain ⟨he, ho⟩ := JoinEnergyWeightParity.weight_parity ch hu hv x y
  filter_upwards [he, ho] with p hp hq
  change EnergySymmetry.wPlus G x y (ch.map p) = EnergySymmetry.wPlus G x y p at hp
  change EnergySymmetry.wMinus G x y (ch.map p) = -EnergySymmetry.wMinus G x y p at hq
  change Surface.w G x y (ch.map p) - EnergySymmetry.wPlus G x y (ch.map p) =
    -(Surface.w G x y p - EnergySymmetry.wPlus G x y p) at hq
  rw [hp, hA p] at hq
  change (Surface.w G x y p - Surface.w G x y (Antipodal.antipodal p)) / 2 =
    Surface.w G x y p - EnergySymmetry.wPlus G x y p
  exact half_difference _ _ _ hq

/-- KY's alternating cancellation for the diagonal scalar mass cross term on the native
surface. -/
theorem alternating (P : Inputs.Frame G A) (inp : Inputs.Bounds P) (x y : Budgets.Triple) :
    MassFields.AlternatingCancellation P x y := by
  letI : IsFiniteMeasure μ := MassFields.finite_native G
  letI : CompactSpace Space := CurveTopology.compact_space
  have hI (i : Fin 3) : Integrable (factor P i) μ := by
    have hc : Continuous (factor P i) :=
      continuous_const.mul ((P.smooth i).continuous.mul (Inputs.smooth_Z P i).continuous)
    exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h := IntegralAlternatingWeight.integral_zero P inp (factor P) hI (fun g => by
    obtain ⟨ch, hm, ha, hb, _, _⟩ := rotation_law P g
    refine ⟨ch, ha, hb, fun i => ae_of_all _ fun p => ?_⟩
    simp only [factor, hm p, phi_law, z_law, Rotation.directionSign]
    ring) x y x
  unfold MassFields.AlternatingCancellation
  refine (integral_congr_ae ?_).trans h
  filter_upwards [weight_eq A x y] with p hp
  change MassFields.wMinus G x y p * MassFields.diagMix P x p =
    EnergySymmetry.wMinus G x y p * (∑ k, x k * factor P k p)
  rw [hp]
  apply congrArg (EnergySymmetry.wMinus G x y p * ·)
  unfold MassFields.diagMix Budgets.dot
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [MassFields.phi, MassFields.u, factor]
  ring

end Bolza.KYBall.IntegralAlternatingMass
